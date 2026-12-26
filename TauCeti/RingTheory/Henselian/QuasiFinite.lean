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

* `TauCeti.HenselianLocalRing.exists_isIdempotentElem_notMem_finite_away`: the idempotent.

## References

* [Stacks Project, Lemma 10.153.3](https://stacks.math.columbia.edu/tag/04GG).
-/

public section

open IsLocalRing TensorProduct

universe u v w

namespace TauCeti.HenselianLocalRing

/-- If a retraction `τ : R →ₐ[A] A` cuts out the prime `P` over the maximal ideal of `A`, then
modulo any prime over `P` every element of `R ⊗[A] B` agrees with its image in `B` under `τ`. -/
private lemma sub_one_tmul_lift_mem {A : Type u} {R : Type w} {B : Type v}
    [CommRing A] [IsLocalRing A]
    [CommRing R] [Algebra A R] [CommRing B] [Algebra A B] {P : Ideal R} (τ : R →ₐ[A] A)
    (hτ : (maximalIdeal A).comap τ = P) (P' : Ideal (R ⊗[A] B)) [P'.LiesOver P]
    (z : R ⊗[A] B) :
    z - 1 ⊗ₜ Algebra.TensorProduct.lift ((Algebra.ofId A B).comp τ) (AlgHom.id A B)
      (fun _ _ ↦ .all _ _) z ∈ P' := by
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    have hr : r - algebraMap A R (τ r) ∈ P := by
      simp [← hτ]
    rw [P'.over_def P, Ideal.under_def, Ideal.mem_comap] at hr
    convert Ideal.mul_mem_right (1 ⊗ₜ b) P' hr using 1
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply,
      ← Algebra.smul_def, TensorProduct.tmul_smul, ← Algebra.smul_def, sub_smul, algebraMap_smul,
      TensorProduct.smul_tmul' r, smul_eq_mul, mul_one]
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem hx hy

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
  let ψ : R ⊗[A] B →ₐ[A] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId A B).comp τ) (AlgHom.id A B) fun _ _ ↦ .all _ _
  have hψ (b : B) : ψ (1 ⊗ₜ b) = b := by simp [ψ]
  refine ⟨ψ e, he.map ψ, fun hmem ↦ heP' ?_, ?_⟩
  · -- `e` and `1 ⊗ ψ e` agree modulo `P`, hence modulo `P'`.
    have h1 : (1 : R) ⊗ₜ[A] ψ e ∈ P' := by
      rw [← hP'q] at hmem
      exact hmem
    have h2 := add_mem (sub_one_tmul_lift_mem τ hτ P' e) h1
    rwa [sub_add_cancel] at h2
  · -- `B[1/ψ e]` is the image of the finite `R`-algebra `(R ⊗ B)[1/e]`.
    let _ : Algebra R A := τ.toRingHom.toAlgebra
    let _ : Algebra R (Localization.Away (ψ e)) :=
      ((algebraMap A (Localization.Away (ψ e))).comp τ.toRingHom).toAlgebra
    have : IsScalarTower R A (Localization.Away (ψ e)) := .of_algebraMap_eq' rfl
    let g : Localization.Away e →+* Localization.Away (ψ e) :=
      Localization.awayMap ψ.toRingHom e
    let gₗ : Localization.Away e →ₗ[R] Localization.Away (ψ e) :=
      { g with
        map_smul' := fun r x ↦ by
          have : g (algebraMap R _ r) = algebraMap R (Localization.Away (ψ e)) r := by
            rw [IsScalarTower.algebraMap_apply R (R ⊗[A] B) (Localization.Away e)]
            refine (IsLocalization.map_eq _ _).trans ?_
            rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
              IsScalarTower.algebraMap_apply A B (Localization.Away (ψ e))]
            simp [ψ]
          simp [Algebra.smul_def, this] }
    have hg : Function.Surjective gₗ :=
      Localization.awayMap_surjective_iff.mpr fun b ↦ ⟨1 ⊗ₜ b, 0, by simp [hψ]⟩
    have : Module.Finite R (Localization.Away (ψ e)) := .of_surjective gₗ hg
    exact .of_restrictScalars_finite R A _

end TauCeti.HenselianLocalRing
