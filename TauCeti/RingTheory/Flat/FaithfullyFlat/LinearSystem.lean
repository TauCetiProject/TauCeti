/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Solutions of linear systems descend along faithfully flat algebras

Let `S` be a faithfully flat algebra over a commutative ring `R`. A linear system with finitely many
equations and coefficients in `R` which has a solution over `S` has a solution over `R`. In module
form: if `f : M → R^κ` is `R`-linear, `κ` is finite, and the image of `b : R^κ` in `S^κ` is an
`S`-linear combination of the images of values of `f`, then `b` is a value of `f`.

## Main results

* `LinearMap.mem_range_of_algebraMap_comp_mem_span`: the descent statement.
-/

public section

open TensorProduct

namespace LinearMap

/-- **Solutions of linear systems descend along faithfully flat algebras**: let `f : M → R^κ` be
linear, with `κ` finite. If the image of `b` in `S^κ`, for `S` a faithfully flat `R`-algebra, is an
`S`-linear combination of the images of values of `f`, then `b` is a value of `f`. -/
theorem mem_range_of_algebraMap_comp_mem_span {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] {κ M : Type*} [Finite κ] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] κ → R) {b : κ → R}
    (h : algebraMap R S ∘ b ∈ Submodule.span S (Set.range fun m ↦ algebraMap R S ∘ f m)) :
    b ∈ range f := by
  classical
  have := Fintype.ofFinite κ
  -- The projection to the cokernel of `f`, extended to `S`, on `S^κ = S ⊗ R^κ`.
  let ψ : (κ → S) →ₗ[S] S ⊗[R] ((κ → R) ⧸ range f) :=
    (range f).mkQ.baseChange S ∘ₗ (TensorProduct.piScalarRight R S S κ).symm.toLinearMap
  have hψ (v : κ → R) : ψ (algebraMap R S ∘ v) = 1 ⊗ₜ (range f).mkQ v := by
    have hv : (TensorProduct.piScalarRight R S S κ).symm (algebraMap R S ∘ v) = 1 ⊗ₜ v := by
      rw [LinearEquiv.symm_apply_eq]
      ext k
      simp [Algebra.algebraMap_eq_smul_one]
    simp only [ψ, coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hv, baseChange_tmul]
  have hspan : Submodule.span S (Set.range fun m ↦ algebraMap R S ∘ f m) ≤ ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, mem_ker, hψ, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self f m), tmul_zero]
  have hb := hspan h
  rw [mem_ker, hψ] at hb
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    ((κ → R) ⧸ range f)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  exact hinj (by simpa using hb)

end LinearMap
