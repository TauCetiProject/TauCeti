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
import TauCeti.FieldTheory.Galois.AxSen
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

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

variable (K : Type*) [NontriviallyNormedField K]

/-- Twisted multiplication detects elements moved by an isometric endomorphism. -/
private theorem fixed_of_eq {C : Type*} [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] [CompleteSpace C] (σ : C →ₐ[K] C) (hσ : Isometry σ) (x : C)
    (h : letI := productSeminormedCommRing K C C
         SpectralCompletion.of (x ⊗ₜ[K] (1 : C)) = SpectralCompletion.of ((1 : C) ⊗ₜ[K] x)) :
    σ x = x := by
  let _ := productSeminormedCommRing K C C
  let f := Algebra.TensorProduct.productMap (AlgHom.id K C) σ
  have hf : f.toRingHom.IsBounded := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [norm_eq_productSeminorm K C C u]
    refine apply_le_mul_productSeminorm (p := normAddGroupSeminorm C)
      IsUltrametricDist.norm_add_le_max (f := f.toLinearMap.toAddMonoidHom) zero_le_one ?_ u
    intro a b
    have hmul : ‖f (a ⊗ₜ[K] b)‖ = 1 * (‖a‖ * ‖b‖) := by
      simp [f, norm_mul, (AddMonoidHomClass.isometry_iff_norm σ).mp hσ b]
    exact hmul.le
  have hpow : IsPowMul (norm : C → ℝ) := fun a n _ ↦ norm_pow a n
  have e := congrArg (SpectralCompletion.lift f.toRingHom hf hpow) h.symm
  simpa [SpectralCompletion.lift_of, f] using e

variable [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

/-- The two maps from the completed algebraic closure to the uniform tensor completion
have equalizer `K` in mixed characteristic. -/
theorem _root_.TauCeti.CompletedAlgClosure.of_tmul_one_eq_of_one_tmul_iff_mem_range
    {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (x : CompletedAlgClosure K) :
    letI := productSeminormedCommRing K (CompletedAlgClosure K) (CompletedAlgClosure K)
    SpectralCompletion.of (x ⊗ₜ[K] (1 : CompletedAlgClosure K)) =
      SpectralCompletion.of ((1 : CompletedAlgClosure K) ⊗ₜ[K] x) ↔
      x ∈ Set.range (algebraMap K (CompletedAlgClosure K)) := by
  let E := SpectralAlgClosure K
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hpE : ‖(p : E)‖ < 1 := by
    simpa using (norm_algebraMap' E (p : K)).trans_lt hpK
  constructor
  · intro h
    have hmap : ⇑(algebraMap K (CompletedAlgClosure K)) =
        fun a : K ↦ (algebraMap K E a : UniformSpace.Completion E) :=
      funext fun a ↦ UniformSpace.Completion.algebraMap_def E K a
    rw [hmap, ← fixedPoints_algEquiv_completion_eq_range K hp hpE]
    intro σ
    exact fixed_of_eq K (MulSemiringAction.toAlgHom K (CompletedAlgClosure K) σ)
      (isometry_smul _ σ) x h
  · rintro ⟨a, rfl⟩
    congr 1
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul a

end TauCeti.Huber.BanachModule
