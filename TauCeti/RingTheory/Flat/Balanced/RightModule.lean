/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pairing
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Vanishing
public import TauCeti.RingTheory.Flat.Balanced.Basic

import Mathlib.Algebra.Module.CharacterModule
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.RingTheory.Flat.Balanced.Homology

/-!
# Tensoring with a flat right module

`TauCeti.Module.BalancedFlat` is stated for left modules, and a right `A`-module `N` is flat if it
is flat as a left module over `Aᵐᵒᵖ`. This file reads flatness of `N` from the functor `N ⊗_A -` on
left `A`-modules. It uses the ideal criterion
`TauCeti.Module.balancedFlat_mulOpposite_of_injective_lTensor` and its converse, that `N ⊗_A -`
preserves injections if `N` is flat (`TauCeti.BalancedTensorProduct.lTensor_injective_of_flat`).

* `TauCeti.Module.BalancedFlat.sum_tmul_eq_zero_iff`: a sum `∑ j, x j ⊗ m j` in `N ⊗_A M` with `N`
  flat vanishes exactly when it vanishes trivially, whether or not the `m j` generate `M`.
* `TauCeti.Module.BalancedFlat.exists_isBalancedAlong_extension`: if `N` is flat, then balanced
  biadditive maps `N × L → P` into a divisible group extend from a submodule `L` of `M` to `N × M`.
* `TauCeti.Module.balancedFlat_mulOpposite_of_exists_extension`: conversely, `N` is flat if balanced
  biadditive maps `N × L → ℚ ⧸ ℤ` extend to `N × A` for every finitely generated left ideal `L`.
* `TauCeti.BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero`: over a left noetherian
  ring, `(∏ i, N i) ⊗_A M → ∏ i, (N i ⊗_A M)` is injective for flat right modules `N i` and *every*
  left module `M`. For finitely presented `M` the map is bijective over any ring and for any right
  modules `N i`; the two hypotheses matter when `M` is not finitely presented. The noetherian
  hypothesis can be weakened to finite generation of the relations between finitely many elements of
  `M` (`TauCeti.BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero_of_fg_ker`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4.
* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), 457–473.
-/

public section

open MulOpposite

universe u v

namespace TauCeti

open BalancedTensorProduct

variable {A : Type u} [Ring A] {N : Type v} [AddCommGroup N] [Module Aᵐᵒᵖ N]

namespace Module

/-- **Vanishing criterion for tensors with a flat right module.** If `N` is flat, then
`∑ j, x j ⊗ m j = 0` in `N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
coefficients with `∑ j, b i j • m j = 0`. The `m j` need not generate `M`. -/
theorem BalancedFlat.sum_tmul_eq_zero_iff {k : Type*} [CommRing k] [SMul k A] [Module k N]
    [IsScalarTower k Aᵐᵒᵖ N] [BalancedFlat Aᵐᵒᵖ N] {M : Type*} [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] {ι : Type*} [Fintype ι] {m : ι → M} {x : ι → N} :
    ∑ j, tmul k A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 :=
  -- Over the ground ring `ℤ`, `A` is an algebra, so tensoring with `N` preserves injections.
  sum_tmul_eq_zero_iff_int.trans <| sum_tmul_eq_zero_iff_of_injective_lTensor
    (lTensor_injective_of_flat (Submodule.injective_subtype _))

/-- Let `N` be a right `R`-module which is flat over `A`, for a ring homomorphism `i : A →+* R`, and
let `P` be a divisible group. Then biadditive maps to `P` balanced along `i` extend from `N × L` to
`N × M`, for every submodule `L` of a left `R`-module `M`. -/
theorem BalancedFlat.exists_isBalancedAlong_extension [BalancedFlat Aᵐᵒᵖ N] {R : Type*} [Ring R]
    [Module Rᵐᵒᵖ N] {i : A →+* R} (hN : ∀ (a : A) (n : N), op a • n = op (i a) • n)
    {P : Type*} [AddCommGroup P] [IsDivisibleBy P ℕ] {M : Type*} [AddCommGroup M] [Module R M]
    (L : Submodule R M) {φ : N →+ L →+ P} (hφ : φ.IsBalancedAlong i) :
    ∃ ψ : N →+ M →+ P, ψ.IsBalancedAlong i ∧ ∀ n (l : L), ψ n l = φ n l := by
  let _ : Module A M := Module.compHom M i
  let _ : Module A L := Module.compHom L i
  let ι : L →ₗ[A] M := { L.subtype with map_smul' := fun _ _ ↦ rfl }
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_isDivisibleBy P).extension_property_addMonoidHom
    (lTensor ℤ N ι).toAddMonoidHom (lTensor_injective_of_flat (i := ι) L.injective_subtype)
    (liftAddHom φ fun a n l ↦ by rw [hN]; exact hφ.map_op_smul a n l)
  refine ⟨curryAddHom χ, isBalancedAlong_curryAddHom hN (fun _ _ ↦ rfl) χ, fun n l ↦ ?_⟩
  have := DFunLike.congr_fun hχ (tmul ℤ A n l)
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, lTensor_tmul, liftAddHom_tmul] at this
  exact (curryAddHom_apply χ n (l : M)).trans this

/-- A right `A`-module `N` is flat if balanced biadditive maps `N × L → ℚ ⧸ ℤ` extend to `N × A` for
every finitely generated left ideal `L` of `A`. -/
theorem balancedFlat_mulOpposite_of_exists_extension
    (H : ∀ L : Ideal A, L.FG → ∀ φ : N →+ L →+ AddCircle (1 : ℚ),
      φ.IsBalancedAlong (RingHom.id A) →
        ∃ ψ : N →+ A →+ AddCircle (1 : ℚ), ψ.IsBalancedAlong (RingHom.id A) ∧
          ∀ n (l : L), ψ n l = φ n l) :
    BalancedFlat Aᵐᵒᵖ N := by
  -- Injectivity of `N ⊗ L → N ⊗ A` is surjectivity on characters.
  refine balancedFlat_mulOpposite_of_injective_lTensor fun L hL ↦
    CharacterModule.dual_surjective_iff_injective.mp fun χ ↦ ?_
  obtain ⟨ψ, hψ, hψχ⟩ := H L hL (curryAddHom χ)
    (isBalancedAlong_curryAddHom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) χ)
  let ψ' : BalancedTensorProduct ℤ A N A →+ AddCircle (1 : ℚ) :=
    liftAddHom ψ (AddMonoidHom.isBalancedAlong_id_iff.mp hψ)
  have hψ' (n : N) (l : L) : ψ' (lTensor ℤ N L.subtype (tmul ℤ A n l)) = χ (tmul ℤ A n l) := by
    rw [lTensor_tmul, liftAddHom_tmul]
    exact (hψχ n l).trans (curryAddHom_apply χ n l)
  -- The dual of a map is composition of characters with it.
  refine ⟨ψ', (CharacterModule.dual_apply _ _).trans (addHom_ext fun n l ↦ ?_)⟩
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  exact hψ' n l

end Module

/-- Let `N i` be flat right `A`-modules, and let `M` be a left `A`-module such that the relations
between finitely many elements of `M` are finitely generated. Then the map
`(∏ i, N i) ⊗_A M → ∏ i, (N i ⊗_A M)` is injective: an element all of whose components vanish is
zero. The condition on `M` holds if `M` is coherent, and for every `M` if `A` is left noetherian
(`TauCeti.BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero`). -/
theorem BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero_of_fg_ker
    {k : Type*} [CommRing k] [SMul k A] {ι : Type*} {N : ι → Type v} [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, Module Aᵐᵒᵖ (N i)] [∀ i, IsScalarTower k Aᵐᵒᵖ (N i)]
    [∀ i, Module.BalancedFlat Aᵐᵒᵖ (N i)] {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (hM : ∀ (n : ℕ) (f : (Fin n → A) →ₗ[A] M), (LinearMap.ker f).FG)
    {z : BalancedTensorProduct k A (∀ i, N i) M}
    (h : ∀ i, rTensor k M (LinearMap.proj (R := Aᵐᵒᵖ) (φ := N) i) z = 0) : z = 0 := by
  obtain ⟨n, x, m, rfl⟩ := exists_sum_tmul_eq z
  -- Trivialize each component over common generators `c` of the relations between the `m j`.
  obtain ⟨r, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (hM n (Fintype.linearCombination A m))
  have hmem (b : Fin n → A) : b ∈ Submodule.span A (Set.range c) ↔ ∑ j, b j • m j = 0 := by
    rw [hc, LinearMap.mem_ker, Fintype.linearCombination_apply]
  have hsol (i : ι) : ∃ y : Fin r → N i, ∀ j, x j i = ∑ s, op (c s j) • y s := by
    obtain ⟨l, b, y, hy, hb⟩ := Module.BalancedFlat.sum_tmul_eq_zero_iff.mp
      (show ∑ j, tmul k A (x j i) (m j) = 0 by simpa using h i)
    exact exists_forall_eq_sum_op_smul_of_mem_span hy fun t ↦ (hmem _).mpr (hb t)
  choose y hy using hsol
  exact sum_tmul_eq_zero_of_eq_sum (b := c) (z := fun s i ↦ y i s)
    (fun j ↦ funext fun i ↦ by simp [hy i j])
    fun s ↦ (hmem _).mp (Submodule.subset_span ⟨s, rfl⟩)

/-- Let `A` be left noetherian and let `N i` be flat right `A`-modules. For every left `A`-module
`M`, the map `(∏ i, N i) ⊗_A M → ∏ i, (N i ⊗_A M)` is injective: an element all of whose components
vanish is zero. -/
theorem BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero [IsNoetherianRing A]
    {k : Type*} [CommRing k] [SMul k A] {ι : Type*} {N : ι → Type v} [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, Module Aᵐᵒᵖ (N i)] [∀ i, IsScalarTower k Aᵐᵒᵖ (N i)]
    [∀ i, Module.BalancedFlat Aᵐᵒᵖ (N i)] {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] {z : BalancedTensorProduct k A (∀ i, N i) M}
    (h : ∀ i, rTensor k M (LinearMap.proj (R := Aᵐᵒᵖ) (φ := N) i) z = 0) : z = 0 :=
  eq_zero_of_forall_rTensor_proj_eq_zero_of_fg_ker (fun _ _ ↦ IsNoetherian.noetherian _) h

end TauCeti
