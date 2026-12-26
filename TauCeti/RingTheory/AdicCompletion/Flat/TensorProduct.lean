/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Tensor products of finite modules with flat complete modules

Let `I` be an ideal of a Noetherian ring `R` and `V` a flat `R`-module which is `I`-adically
complete and separated. Then `M ⊗[R] V` is `I`-adically complete and separated for every finite
`R`-module `M` (`IsAdicComplete.tensorProduct_of_flat`). For `V = R` this is the completeness of
finite modules over a complete Noetherian ring, but `V` is not assumed finite: the main example is
the `I`-adic completion of a free module of infinite rank, an orthonormalizable module. Thus
`M ⊗[R] V` agrees with the `I`-adically completed tensor product, and maps into or out of it are
determined by their reductions modulo the powers of `I`.

Precompleteness needs neither flatness nor a Noetherian hypothesis: `V ⊗[R] M` is a quotient of a
finite power of `V` (`IsPrecomplete.tensorProduct_of_finite`). Separatedness is the statement that
the kernel of a surjection `V ⊗[R] R ^ n → V ⊗[R] M` is closed. It follows from a general
criterion (`IsHausdorff.of_exact_of_surjective`): the cokernel of a map `ψ : L → P` from a
precomplete module to a separated one is separated as soon as the filtration that `ψ` pulls back
from `P` is bounded by a shift of the adic filtration of `L`, since a sequence in the image of `ψ`
converging to `p` then lifts to a convergent sequence in `L`. For `ψ` the tensor product with `V`
of the inclusion of the kernel `K` of `R ^ n → M`, the Artin–Rees lemma provides the shift on `K`,
and flatness of `V` carries it to `V ⊗[R] K` (`Module.Flat.comap_lTensor_smul_top_le`).

## Main results

* `IsPrecomplete.tensorProduct_of_finite`: `V ⊗[R] M` is precomplete for precomplete `V` and
  finite `M`.
* `IsHausdorff.of_exact_of_surjective`: separatedness of a cokernel from a bound on the filtration
  induced on the source.
* `Module.Flat.comap_lTensor_smul_top_le`: tensoring with a flat module preserves bounds
  `f⁻¹(J N) ≤ L M` on the filtrations induced by a linear map `f : M → N`.
* `IsAdicComplete.tensorProduct_of_flat`: over a Noetherian ring, `M ⊗[R] V` is complete for
  finite `M` and flat complete `V`.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Lemma B.6 (2), for orthonormalizable `V`.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] (I : Ideal R)
  {M N V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup V] [Module R V]

/-- The tensor product of an `I`-adically precomplete module with a finite module is
`I`-adically precomplete: it is a quotient of a finite power of the precomplete module. -/
theorem IsPrecomplete.tensorProduct_of_finite [IsPrecomplete I V] [Module.Finite R M] :
    IsPrecomplete I (V ⊗[R] M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : IsPrecomplete I (V ⊗[R] (Fin n → R)) := .of_surjective I
    (piScalarRight R R V (Fin n)).symm.toLinearMap (piScalarRight R R V _).symm.surjective
  exact .of_surjective I (f.lTensor V) (LinearMap.lTensor_surjective V hf)

variable {I} in
/-- **Separatedness of a cokernel.** Let `ψ : L → P` and `φ : P → Q` form an exact sequence
`L → P → Q → 0`, with `L` precomplete and `P` separated for the `I`-adic topology. If the
filtration `ψ⁻¹(I ^ (n + k) P)` on `L` is bounded by `I ^ n L` for a fixed shift `k`, then the
image of `ψ` is closed, that is, `Q` is `I`-adically separated. -/
theorem IsHausdorff.of_exact_of_surjective {L P Q : Type*} [AddCommGroup L] [Module R L]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [IsPrecomplete I L]
    [IsHausdorff I P] {ψ : L →ₗ[R] P} {φ : P →ₗ[R] Q} (hexact : Function.Exact ψ φ)
    (hφ : Function.Surjective φ) {k : ℕ}
    (hk : ∀ n, (I ^ (n + k) • ⊤ : Submodule R P).comap ψ ≤ I ^ n • ⊤) :
    IsHausdorff I Q := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hφ x
  -- Approximate `p` modulo `I ^ (n + k) P` by elements `ψ (l n)` of the image of `ψ`.
  have happrox (n : ℕ) : ∃ l : L, p - ψ l ∈ I ^ (n + k) • (⊤ : Submodule R P) := by
    have hmem : φ p ∈ (I ^ (n + k) • ⊤ : Submodule R P).map φ := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
      exact SModEq.zero.mp (hx (n + k))
    obtain ⟨y, hy, hyp⟩ := hmem
    obtain ⟨l, hl⟩ := (hexact (p - y)).mp (by rw [map_sub, hyp, sub_self])
    exact ⟨l, by rwa [hl, sub_sub_cancel]⟩
  choose l hl using happrox
  have hmono (n : ℕ) : I ^ (n + 1 + k) • (⊤ : Submodule R P) ≤ I ^ (n + k) • ⊤ :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
  -- The approximations form a Cauchy sequence in `L`, by the bound on the induced filtration.
  obtain ⟨l₀, hl₀⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := I) (u := l)
    fun n ↦ hk n <| by
      simpa [map_sub] using Submodule.sub_mem _ (hl n) (hmono n (hl (n + 1)))
  -- Its limit `l₀` satisfies `ψ l₀ = p`, so `φ p = 0`.
  have hp : p = ψ l₀ := by
    refine sub_eq_zero.mp <| IsHausdorff.haus' (I := I) (p - ψ l₀) fun n ↦ SModEq.zero.mpr ?_
    have h₁ : p - ψ (l n) ∈ I ^ n • (⊤ : Submodule R P) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hl n)
    have h₂ : ψ (l n - l₀) ∈ I ^ n • (⊤ : Submodule R P) :=
      Submodule.smul_top_le_comap_smul_top _ ψ (hl₀ n)
    simpa [map_sub] using Submodule.add_mem _ h₁ h₂
  rw [hp, hexact.apply_apply_eq_zero]

/-- After reduction modulo `I • ⊤`, tensoring with `V` kills `I • ⊤`: the ideal `I` annihilates
`V ⊗[R] (M ⧸ I M)`. -/
theorem LinearMap.smul_top_le_ker_lTensor_mkQ :
    (I • ⊤ : Submodule R (V ⊗[R] M)) ≤ LinearMap.ker ((I • ⊤ : Submodule R M).mkQ.lTensor V) := by
  refine Submodule.smul_le.mpr fun a ha z _ ↦ ?_
  rw [LinearMap.mem_ker, map_smul]
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp_all [smul_add]
  | tmul v m =>
    rw [LinearMap.lTensor_tmul, ← tmul_smul, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial), tmul_zero]

/-- **Flatness preserves bounds on induced filtrations.** Let `f : M → N` be a linear map with
`f⁻¹(J N) ≤ L M` for ideals `J` and `L`. Tensoring with a flat module `V` preserves this bound:
`(V ⊗ f)⁻¹(J (V ⊗ N)) ≤ L (V ⊗ M)`. With the Artin–Rees lemma this bounds the filtration that a
submodule of a finite module tensored with `V` inherits. -/
theorem Module.Flat.comap_lTensor_smul_top_le [Module.Flat R V] {f : M →ₗ[R] N} {J L : Ideal R}
    (h : (J • ⊤ : Submodule R N).comap f ≤ L • ⊤) :
    (J • ⊤ : Submodule R (V ⊗[R] N)).comap (f.lTensor V) ≤ L • ⊤ := by
  set g := (J • ⊤ : Submodule R N).mkQ ∘ₗ f
  have hker : LinearMap.ker g ≤ L • ⊤ := by
    rwa [LinearMap.ker_comp, Submodule.ker_mkQ]
  intro x hx
  have hgx : g.lTensor V x = 0 := by
    rw [LinearMap.lTensor_comp_apply]
    exact LinearMap.smul_top_le_ker_lTensor_mkQ J hx
  -- By flatness, the kernel of `V ⊗ g` is the image of `V ⊗ ker g`.
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact V (LinearMap.exact_subtype_ker_map g) x).mp hgx
  have hfac : (LinearMap.ker g).subtype =
      (L • ⊤ : Submodule R M).subtype ∘ₗ Submodule.inclusion hker := rfl
  rw [hfac, LinearMap.lTensor_comp_apply]
  simpa using AlgebraTensorModule.range_lTensor_subtype_smul_top_le (S := R) (N := V)
    (Ideal.map_id L).le ⟨_, rfl⟩

/-- **Tensor products of finite modules with flat complete modules are complete.** Over a
Noetherian ring, for a finite module `M` and a flat `I`-adically complete module `V`, the tensor
product `M ⊗[R] V` is `I`-adically complete. This is Emerton's Lemma B.6 (2) for an
orthonormalizable `V`. -/
theorem IsAdicComplete.tensorProduct_of_flat [IsNoetherianRing R] [Module.Finite R M]
    [Module.Flat R V] [IsAdicComplete I V] : IsAdicComplete I (M ⊗[R] V) := by
  suffices IsHausdorff I (V ⊗[R] M) by
    have := IsPrecomplete.tensorProduct_of_finite I (V := V) (M := M)
    have : IsAdicComplete I (V ⊗[R] M) := {}
    exact .of_linearEquiv (TensorProduct.comm R V M)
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
