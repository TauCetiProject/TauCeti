/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Linear independence and rank bounds for derived complete modules

Let `R` be a commutative ring, `I` an ideal of `R`, `f ∈ I`, and `M` a derived `I`-complete
`R`-module (`TauCeti.IsDerivedComplete`). By derived Nakayama
(`TauCeti.IsDerivedComplete.eq_bot_of_le_pointwise_smul`), any `f`-divisible submodule of `M` is
zero; hence every `R`-linear map `ω : E →ₗ[R] M` kills every `f`-divisible submodule of `E`
(`TauCeti.IsDerivedComplete.map_eq_bot_of_le_pointwise_smul`).

Now let `A` be an `R`-algebra, `N` an `A`-module, and `g : A ⊗[R] M →ₗ[A] N` an `A`-linear map
whose kernel is `f`-divisible. For every `R`-linear functional `φ : A →ₗ[R] R`, the contraction
`a ⊗ₜ m ↦ φ a • m` vanishes on `LinearMap.ker g`
(`TauCeti.IsDerivedComplete.tensorLift_lsmul_eq_zero_of_ker_divisible`). When `A` admits a
separating family of `R`-linear functionals `coord : ι → A →ₗ[R] R` (for instance, a basis or an
adic topological basis via `TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`), `g` preserves
linear independence on `1 ⊗ₜ M`:

* `TauCeti.IsDerivedComplete.linearIndependent_map_one_tmul`: `j ↦ g (1 ⊗ₜ[R] v j)` is `A`-linearly
  independent whenever `v : κ → M` is `R`-linearly independent.
* `TauCeti.IsDerivedComplete.lift_rank_le_of_ker_divisible`,
  `TauCeti.IsDerivedComplete.rank_le_of_ker_divisible`: `Module.rank R M ≤ Module.rank A N`.
* `TauCeti.IsDerivedComplete.rank_lt_aleph0_of_finite`: if `A` is nontrivial and `N` is finitely
  generated over `A`, then `Module.rank R M < Cardinal.aleph0`.
* `TauCeti.IsDerivedComplete.injective_of_ker_divisible_of_free`: if `M` is free over `R`, then
  `g` is injective.

## References

* ShortProof, `grh/src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` in
  <https://github.com/lsernau/grh-lean/tree/cf8d57980d503952316f62ee86a46790e7d60e8c>,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The coordinate-contraction argument for preserving
  linear independence and bounding rank follows the `h_indep` step of
  `New.Variety.bijective_pullₗ_toCrysBaseChange`.
-/

public section

open TensorProduct
open scoped Pointwise

namespace TauCeti.IsDerivedComplete

universe uR uM uA uN uι uκ

variable {R : Type uR} [CommRing R] {I : Ideal R} {f : R}
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- An `R`-linear map into a derived `I`-complete module annihilates every `f`-divisible submodule
(`f ∈ I`). -/
theorem map_eq_bot_of_le_pointwise_smul (hM : IsDerivedComplete I M) (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) : K.map ω = ⊥ := by
  refine hM.eq_bot_of_le_pointwise_smul hf ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x f K).mp (hK hx)
  exact (Submodule.mem_smul_pointwise_iff_exists _ f _).mpr
    ⟨ω y, ⟨y, hy, rfl⟩, (map_smul ω f y).symm⟩

/-- Elementwise form of `TauCeti.IsDerivedComplete.map_eq_bot_of_le_pointwise_smul`: an `R`-linear
map into a derived `I`-complete module vanishes on every element of an `f`-divisible submodule. -/
theorem apply_eq_zero_of_le_pointwise_smul (hM : IsDerivedComplete I M) (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) {x : E} (hx : x ∈ K) : ω x = 0 :=
  (Submodule.eq_bot_iff _).mp (hM.map_eq_bot_of_le_pointwise_smul hf ω hK) _
    (Submodule.mem_map_of_mem hx)

section BaseChange

variable {A : Type uA} [CommRing A] [Algebra R A]
variable {N : Type uN} [AddCommGroup N] [Module A N]

/-- Let `M` be a derived `I`-complete `R`-module, `f ∈ I`, and `g : A ⊗[R] M →ₗ[A] N` an `A`-linear
map whose kernel is `f`-divisible. Then for every `R`-linear functional `φ : A →ₗ[R] R`, the
contraction `a ⊗ₜ m ↦ φ a • m` vanishes on `LinearMap.ker g`. -/
theorem tensorLift_lsmul_eq_zero_of_ker_divisible (hM : IsDerivedComplete I M) (hf : f ∈ I)
    (g : A ⊗[R] M →ₗ[A] N) (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    (φ : A →ₗ[R] R) {z : A ⊗[R] M} (hz : z ∈ LinearMap.ker g) :
    TensorProduct.lift (LinearMap.lsmul R M ∘ₗ φ) z = 0 := by
  refine hM.apply_eq_zero_of_le_pointwise_smul hf (TensorProduct.lift (LinearMap.lsmul R M ∘ₗ φ))
    (K := (LinearMap.ker g).restrictScalars R) (fun x hx ↦ ?_) hz
  obtain ⟨y, hy, rfl⟩ := hker x hx
  exact (Submodule.mem_smul_pointwise_iff_exists _ f _).mpr ⟨y, hy, rfl⟩

/-- **Preservation of linear independence across a divisible-kernel base-change map.**
Let `M` be a derived `I`-complete `R`-module, `f ∈ I`, and `g : A ⊗[R] M →ₗ[A] N` an `A`-linear map
with `f`-divisible kernel. If `A` admits a separating family of `R`-linear functionals
`coord : ι → A →ₗ[R] R`, then for every `R`-linearly independent family `v : κ → M`, the family
`j ↦ g (1 ⊗ₜ[R] v j)` is `A`-linearly independent in `N`. -/
theorem linearIndependent_map_one_tmul (hM : IsDerivedComplete I M) (hf : f ∈ I)
    (g : A ⊗[R] M →ₗ[A] N) (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0)
    {κ : Type uκ} {v : κ → M} (hv : LinearIndependent R v) :
    LinearIndependent A fun j : κ ↦ g (1 ⊗ₜ[R] v j) := by
  rw [linearIndependent_iff']
  intro s a hsum j hj
  refine hcoord (a j) fun i ↦ linearIndependent_iff'.mp hv s (fun k ↦ coord i (a k)) ?_ j hj
  have hz : ∑ k ∈ s, a k ⊗ₜ[R] v k ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sum]
    simpa only [← map_smul g, smul_tmul', smul_eq_mul, mul_one] using hsum
  have hω := hM.tensorLift_lsmul_eq_zero_of_ker_divisible hf g hker (coord i) hz
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearMap.lsmul_apply] using hω

/-- Universe-polymorphic rank bound: under the hypotheses of
`TauCeti.IsDerivedComplete.linearIndependent_map_one_tmul`, when `A` is nontrivial the `R`-rank of
`M` is at most the `A`-rank of `N`. -/
theorem lift_rank_le_of_ker_divisible [Nontrivial A] (hM : IsDerivedComplete I M) (hf : f ∈ I)
    (g : A ⊗[R] M →ₗ[A] N) (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Cardinal.lift.{uN} (Module.rank R M) ≤ Cardinal.lift.{uM} (Module.rank A N) := by
  have hbdd :
      BddAbove (Set.range fun s : {s : Set M // LinearIndepOn R id s} ↦ Cardinal.mk s.val) :=
    ⟨Cardinal.mk M, by rintro _ ⟨s, rfl⟩; exact Cardinal.mk_set_le s.val⟩
  rw [Module.rank_def, Cardinal.lift_iSup hbdd]
  refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
  exact (hM.linearIndependent_map_one_tmul hf g hker coord hcoord hs).cardinal_lift_le_rank

/-- Same-universe specialization of `TauCeti.IsDerivedComplete.lift_rank_le_of_ker_divisible`:
`Module.rank R M ≤ Module.rank A N`. -/
theorem rank_le_of_ker_divisible [Nontrivial A] {M : Type uM} [AddCommGroup M] [Module R M]
    {N : Type uM} [AddCommGroup N] [Module A N]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Module.rank R M ≤ Module.rank A N := by
  simpa only [Cardinal.lift_id] using hM.lift_rank_le_of_ker_divisible hf g hker coord hcoord

/-- If `M` is derived `I`-complete, `A` is nontrivial with separating `R`-linear functionals, and
`g : A ⊗[R] M →ₗ[A] N` has `f`-divisible kernel (`f ∈ I`) with `N` finitely generated over `A`,
then `M` has finite `R`-rank (`Module.rank R M < Cardinal.aleph0`). -/
theorem rank_lt_aleph0_of_finite [Nontrivial A] [Module.Finite A N]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Module.rank R M < Cardinal.aleph0 := by
  have hle := hM.lift_rank_le_of_ker_divisible hf g hker coord hcoord
  have hlt : Cardinal.lift.{uM} (Module.rank A N) < Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_lt.{uN, uM}.mpr (Module.rank_lt_aleph0 A N)
  exact Cardinal.lift_lt.{uM, uN}.mp <| by
    simpa only [Cardinal.lift_aleph0] using hle.trans_lt hlt

/-- If `M` is a free derived `I`-complete `R`-module and `A` admits separating `R`-linear
functionals, then any `A`-linear map `g : A ⊗[R] M →ₗ[A] N` with `f`-divisible kernel (`f ∈ I`)
is injective. -/
theorem injective_of_ker_divisible_of_free [Module.Free R M]
    (hM : IsDerivedComplete I M) (hf : f ∈ I) (g : A ⊗[R] M →ₗ[A] N)
    (hker : ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, f • y = x)
    {ι : Type uι} (coord : ι → A →ₗ[R] R) (hcoord : ∀ a : A, (∀ i, coord i a = 0) → a = 0) :
    Function.Injective g := by
  let b := Module.Free.chooseBasis R M
  let bA := b.baseChange A
  have hindep : LinearIndependent A (g ∘ bA) := by
    simpa only [Function.comp_def, bA, Module.Basis.baseChange_apply] using
      hM.linearIndependent_map_one_tmul hf g hker coord hcoord b.linearIndependent
  refine (injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_
  have hlin : Finsupp.linearCombination A (g ∘ bA) (bA.repr x) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simpa only [Function.comp_apply, ← map_smul, ← map_sum, Finsupp.linearCombination_apply,
      Finsupp.sum] using (congrArg g (bA.linearCombination_repr x)).trans hx
  exact bA.repr.injective (by simpa only [map_zero] using hindep (hlin.trans (map_zero _).symm))

end BaseChange

end TauCeti.IsDerivedComplete
