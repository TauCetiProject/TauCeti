/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Etale.QuasiFinite
import TauCeti.RingTheory.Henselian.Etale

/-!
# Quasi-finite algebras over a Henselian local ring

Let `A` be a Henselian local ring and `B` an `A`-algebra of finite type. If `B` is quasi-finite
at a prime `q` lying over the maximal ideal of `A`, then `q` has a clopen neighbourhood in
`Spec B` which is finite over `A`: there is an idempotent `e ∉ q` such that `B[1/e]` is a finite
`A`-module.

## Main results

* `Ideal.exists_isIdempotentElem_notMem_finite_away`: the idempotent.

## References

* [Stacks Project, Lemma 10.153.3](https://stacks.math.columbia.edu/tag/04GG).
-/

public section

open IsLocalRing TensorProduct TauCeti.HenselianLocalRing

universe u v

namespace Ideal

/-- **The finite part at a point of a quasi-finite algebra over a Henselian local ring.** Let `B`
be an algebra of finite type over a Henselian local ring `A`, and `q` a prime of `B` lying over the
maximal ideal of `A` at which `B` is quasi-finite. Then some idempotent `e ∉ q` of `B` has
`B[1/e]` finite over `A`. -/
@[stacks 04GG]
theorem exists_isIdempotentElem_notMem_finite_away {A : Type u} {B : Type v} [CommRing A]
    [HenselianLocalRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (q : Ideal B)
    [q.IsPrime] [q.LiesOver (maximalIdeal A)] [Algebra.QuasiFiniteAt A q] :
    ∃ e : B, IsIdempotentElem e ∧ e ∉ q ∧ Module.Finite A (Localization.Away e) := by
  -- Over an étale neighbourhood `R` of the closed point, the finite part splits off.
  obtain ⟨R, _, _, _, P, _, _, e, he, P', _, _, hP'q, heP', hbij, _, -⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (maximalIdeal A) q
  -- Since `A` is Henselian, `R` has a retraction `τ` onto `A` through the chosen point `P`.
  obtain ⟨τ, hτ, -⟩ := existsUnique_algHom_comap_maximalIdeal_of_residueFieldMap_surjective
    (R := A) (𝔮 := P) (P.over_def (maximalIdeal A)).symm hbij.surjective
  -- Through `τ`, the algebra `B` is an `R`-algebra and a quotient of `R ⊗[A] B`.
  let _ : Algebra R A := τ.toRingHom.toAlgebra
  let _ : Algebra R B := ((algebraMap A B).comp τ.toRingHom).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : IsScalarTower A R B := .of_algebraMap_eq fun a ↦ by simp [RingHom.algebraMap_toAlgebra]
  let ψ : R ⊗[A] B →ₐ[R] B := AlgHom.liftEquiv A R B B (AlgHom.id A B)
  have hψ (b : B) : ψ (1 ⊗ₜ b) = b := by simp [ψ]
  have hψτ (r : R) : ψ (r ⊗ₜ 1) = algebraMap A B (τ r) := by
    simp [ψ, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  refine ⟨ψ e, he.map ψ, fun hmem ↦ heP' ?_, ?_⟩
  · -- `P'` is the preimage of `q` under `ψ`: both lie over `P` and restrict to `q` on `B`.
    have : (q.comap ψ.toRingHom).LiesOver P := ⟨by
      ext r
      simp [← hτ, q.over_def (maximalIdeal A), hψτ]⟩
    have hP' : P' = q.comap ψ.toRingHom :=
      eq_of_comap_eq_comap_of_bijective_residueFieldMap hbij _ _ <| by
        rw [hP'q]
        ext b
        simp [hψ]
    simpa [hP'] using hmem
  · -- `B[1/ψ e]` is the image of the finite `R`-algebra `(R ⊗ B)[1/e]`.
    have : Module.Finite R (Localization.Away (ψ e)) :=
      .of_surjective (Localization.awayMapₐ ψ e).toLinearMap
        (IsLocalization.Away.mapₐ_surjective_of_surjective e fun b ↦ ⟨1 ⊗ₜ b, hψ b⟩)
    have : IsScalarTower R A (Localization.Away (ψ e)) := .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R B, IsScalarTower.algebraMap_apply R A B,
        ← IsScalarTower.algebraMap_apply A B]
    exact .of_restrictScalars_finite R A _

end Ideal
