/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Tensor products of finite modules with flat complete modules

Let `I` be an ideal of a Noetherian ring `R` and `V` a flat `R`-module which is `I`-adically
complete and separated. Then `V ⊗[R] M` is `I`-adically complete and separated for every finite
`R`-module `M` (`IsAdicComplete.tensorProduct_of_flat`). For `V = R` this is the completeness of
finite modules over a complete Noetherian ring, but `V` is not assumed finite: the main example is
the `I`-adic completion of a free module of infinite rank, an orthonormalizable module. Thus
`V ⊗[R] M` agrees with the `I`-adically completed tensor product, and maps into it are determined
by their reductions modulo the powers of `I`.

Precompleteness needs neither flatness nor a Noetherian hypothesis: `V ⊗[R] M` is a quotient of a
finite power of `V` (`IsPrecomplete.tensorProduct_of_finite`). Separatedness is the statement that
the kernel of a surjection `V ⊗[R] R ^ n → V ⊗[R] M` is closed. It follows from the separatedness
criterion for cokernels `IsHausdorff.of_exact_of_surjective`, applied to the tensor product with
`V` of the inclusion of the kernel `K` of `R ^ n → M`: the Artin–Rees lemma bounds the filtration
induced on `K`, and flatness of `V` carries the bound to `V ⊗[R] K`
(`Module.Flat.comap_lTensor_smul_top_le`).

## Main results

* `IsAdicComplete.tensorProduct_of_flat`: over a Noetherian ring, `V ⊗[R] M` is complete for
  finite `M` and flat complete `V`.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemma B.6 (2), for orthonormalizable `V`.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] (I : Ideal R)
  {M V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- **Tensor products of flat complete modules with finite modules are complete.** Over a
Noetherian ring, for a flat `I`-adically complete module `V` and a finite module `M`, the tensor
product `V ⊗[R] M` is `I`-adically complete. This is Emerton's Lemma B.6 (2) for an
orthonormalizable `V`; `TensorProduct.comm` gives the same for `M ⊗[R] V`. -/
theorem IsAdicComplete.tensorProduct_of_flat [IsNoetherianRing R] [Module.Finite R M]
    [Module.Flat R V] [IsAdicComplete I V] : IsAdicComplete I (V ⊗[R] M) := by
  suffices IsHausdorff I (V ⊗[R] M) by
    have := IsPrecomplete.tensorProduct_of_finite I (V := V) (M := M)
    exact {}
  -- `V ⊗ K → V ⊗ Rⁿ → V ⊗ M → 0` is exact for the kernel `K` of a surjection `Rⁿ → M`.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : IsHausdorff I (V ⊗[R] (Fin n → R)) := .of_injective I
    (piScalarRight R R V (Fin n)).toLinearMap (piScalarRight R R V _).injective
  have : IsPrecomplete I (V ⊗[R] LinearMap.ker f) := .tensorProduct_of_finite I
  obtain ⟨k, hk⟩ := AdicCompletion.exists_comap_pow_add_smul_top_le I
    (LinearMap.ker f).injective_subtype
  exact .of_exact_of_surjective
    (lTensor_exact V (LinearMap.exact_subtype_ker_map f) hf) (LinearMap.lTensor_surjective V hf)
    fun n ↦ Module.Flat.comap_lTensor_smul_top_le (hk n)
