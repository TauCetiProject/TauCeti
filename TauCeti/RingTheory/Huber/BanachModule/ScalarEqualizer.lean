/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.Basic
public import TauCeti.Analysis.Normed.Ring.SpectralCompletion
public import TauCeti.RingTheory.Huber.BanachModule.ProductSeminorm
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.CharP.Algebra
import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Completion

/-!
# Scalar equalizer in the uniform tensor completion

Let `K` be a complete nonarchimedean field of mixed characteristic and `C` its completed
algebraic closure. In the spectral completion of `C ⊗[K] C` for the product seminorm,
the two images of an element of `C` agree exactly for scalars in `K`.

For each Galois automorphism `σ`, twisted multiplication `x ⊗ y ↦ x * σ(y)` extends to
this completion. The equalizer therefore lies in the fixed field, computed by Ax–Sen–Tate.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory II: imperfect period rings*,
  Proposition 8.2.1, p. 162 (scalar case in mixed characteristic).
-/

public section

open TensorProduct

namespace TauCeti.Huber.BanachModule

section Product

variable (R A B : Type*) [CommRing R] [NormedCommRing A] [NormedCommRing B]
  [Algebra R A] [Algebra R B]

/-- The nonarchimedean product seminorm as a ring seminorm. -/
noncomputable def productRingSeminorm : RingSeminorm (A ⊗[R] B) where
  toAddGroupSeminorm := productSeminorm R A B
  mul_le' u v := by
    refine apply_le_mul_productSeminorm isNonarchimedean_productSeminorm
      (f := AddMonoidHom.mulLeft u) (apply_nonneg (productSeminorm R A B) u) ?_ v
    intro x y
    rw [mul_comm (productSeminorm R A B u)]
    refine apply_le_mul_productSeminorm isNonarchimedean_productSeminorm
      (f := AddMonoidHom.mulRight (x ⊗ₜ[R] y)) (mul_nonneg (norm_nonneg x) (norm_nonneg y)) ?_ u
    intro a b
    -- Expose multiplication under the additive homomorphism.
    change productSeminorm R A B ((a ⊗ₜ[R] b) * (x ⊗ₜ[R] y)) ≤ _
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine (productSeminorm_tmul_le _ _).trans ?_
    calc
      _ ≤ ‖a‖ * ‖x‖ * (‖b‖ * ‖y‖) :=
        mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

/-- The tensor product with its product seminorm, for forming its spectral completion. -/
noncomputable abbrev productSeminormedCommRing : SeminormedCommRing (A ⊗[R] B) :=
  { (productRingSeminorm R A B).toSeminormedRing with mul_comm := mul_comm }

end Product

variable (K : Type*) [NontriviallyNormedField K]

/-- Twisted multiplication detects elements moved by an isometric endomorphism. -/
private theorem fixed_of_eq {C : Type*} [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] [CompleteSpace C] (σ : C →ₐ[K] C) (hσ : Isometry σ) (x : C)
    (h : letI := productSeminormedCommRing K C C
         SpectralCompletion.of (x ⊗ₜ[K] (1 : C)) = SpectralCompletion.of ((1 : C) ⊗ₜ[K] x)) :
    σ x = x := by
  let _ := productSeminormedCommRing K C C
  let f := Algebra.TensorProduct.lift (AlgHom.id K C) σ (fun _ _ ↦ Commute.all _ _)
  have hf : f.toRingHom.IsBounded := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    refine apply_le_mul_productSeminorm (p := normAddGroupSeminorm C)
      IsUltrametricDist.norm_add_le_max (f := f.toLinearMap.toAddMonoidHom) zero_le_one ?_ u
    intro a b
    have hb : ‖σ b‖ = ‖b‖ := by
      simpa only [map_zero, dist_zero_right] using hσ.dist_eq b 0
    -- Expose the underlying algebra map for the tensor computation.
    change ‖f (a ⊗ₜ[K] b)‖ ≤ _
    simp [f, norm_mul, hb]
  have hpow : IsPowMul (norm : C → ℝ) := fun a n _ ↦ norm_pow a n
  have e := congrArg (SpectralCompletion.lift f.toRingHom hf hpow) h.symm
  have he := (SpectralCompletion.lift_of hf hpow ((1 : C) ⊗ₜ[K] x)).symm.trans
    (e.trans (SpectralCompletion.lift_of hf hpow (x ⊗ₜ[K] (1 : C))))
  simpa [f] using he

variable [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

/-- The two maps from the completed algebraic closure to the uniform tensor completion
have equalizer `K` in mixed characteristic. -/
theorem tmul_one_eq_one_tmul_iff_mem_range {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (x : CompletedAlgClosure K) :
    letI := productSeminormedCommRing K (CompletedAlgClosure K) (CompletedAlgClosure K)
    SpectralCompletion.of (x ⊗ₜ[K] (1 : CompletedAlgClosure K)) =
      SpectralCompletion.of ((1 : CompletedAlgClosure K) ⊗ₜ[K] x) ↔
      x ∈ Set.range (algebraMap K (CompletedAlgClosure K)) := by
  let E := SpectralAlgClosure K
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : IsIsometricSMul (E ≃ₐ[K] E) E := ⟨fun σ ↦ σ.toAlgHom.isometry⟩
  have hpE : ‖(p : E)‖ < 1 := by
    simpa using (norm_algebraMap' E (p : K)).trans_lt hpK
  constructor
  · intro h
    -- Write the scalar map as the composite through the algebraic closure.
    change x ∈ Set.range fun a : K ↦ (algebraMap K E a : UniformSpace.Completion E)
    rw [← fixedPoints_algEquiv_completion_eq_range K hp hpE]
    intro σ
    exact fixed_of_eq K (MulSemiringAction.toAlgHom K (CompletedAlgClosure K) σ)
      (isometry_smul _ σ) x h
  · rintro ⟨a, rfl⟩
    congr 1
    rw [Algebra.algebraMap_eq_smul_one]
    exact TensorProduct.smul_tmul _ _ _

end TauCeti.Huber.BanachModule
