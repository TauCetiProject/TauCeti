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
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Basic
import TauCeti.RingTheory.Flat.Balanced.Tor

/-!
# Tensoring with a flat right module

`TauCeti.Module.BalancedFlat` is stated for left modules, and a right `A`-module `N` is flat if it
is flat as a left module over `Aᵐᵒᵖ`. This file reads flatness of `N` from the functor `N ⊗_A -` on
left `A`-modules.

* `TauCeti.Module.BalancedFlat.injective_lTensor`: if `N` is flat, then `N ⊗_A -` preserves
  injections.
* `TauCeti.Module.balancedFlat_mulOpposite_of_injective_lTensor`: conversely, `N` is flat if
  `N ⊗_A I → N ⊗_A A` is injective for every finitely generated left ideal `I`.
* `TauCeti.Module.BalancedFlat.sum_tmul_eq_zero_iff`: a sum `∑ j, x j ⊗ m j` in `N ⊗_A M` with `N`
  flat vanishes exactly when it vanishes trivially, whether or not the `m j` generate `M`.
* `TauCeti.Module.BalancedFlat.exists_isBalancedAlong_extension`: if `N` is flat, then balanced
  biadditive maps `N × L → P` into a divisible group extend from a submodule `L` of `M` to `N × M`.
* `TauCeti.Module.balancedFlat_mulOpposite_of_exists_extension`: conversely, `N` is flat if balanced
  biadditive maps `N × L → ℚ ⧸ ℤ` extend to `N × A` for every finitely generated left ideal `L`.
* `TauCeti.BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero`: over a left noetherian
  ring, `(∏ i, N i) ⊗_A M → ∏ i, (N i ⊗_A M)` is injective for flat right modules `N i` and *every*
  left module `M`. For finitely presented `M` the map is bijective over any ring and for any right
  modules `N i`; the two hypotheses matter when `M` is not finitely presented.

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

variable {A : Type u} [Ring A] {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N]

namespace Module

/-- Tensoring with a flat right module preserves injections of left modules. -/
theorem BalancedFlat.injective_lTensor [BalancedFlat Aᵐᵒᵖ N] {P Q : Type u} [AddCommGroup P]
    [Module A P] [AddCommGroup Q] [Module A Q] {g : P →ₗ[A] Q} (hg : Function.Injective g) :
    Function.Injective (lTensor ℤ N g) := by
  -- Exchange the factors, regarding `P` and `Q` as right modules over `Aᵐᵒᵖ`.
  let _ : Module Aᵐᵒᵖᵐᵒᵖ P := opOpModule A P
  let _ : Module Aᵐᵒᵖᵐᵒᵖ Q := opOpModule A Q
  let g' : P →ₗ[Aᵐᵒᵖᵐᵒᵖ] Q := { g with map_smul' := fun a p ↦ g.map_smul a.unop.unop p }
  have h := BalancedFlat.injective_rTensor (M := N) (i := g') hg
  let eP := reverseEquiv ℤ A (V := N) (W := P) fun _ _ ↦ rfl
  let eQ := reverseEquiv ℤ A (V := N) (W := Q) fun _ _ ↦ rfl
  have hcomp : eQ ∘ lTensor ℤ N g = rTensor ℤ N g' ∘ eP := funext fun z ↦ by
    simp only [Function.comp_apply, lTensor_eq_map, rTensor_eq_map]
    exact reverseEquiv_map ℤ A _ _ _ _ _ _ z
  exact Function.Injective.of_comp (f := eQ) (hcomp ▸ h.comp eP.injective)

/-- A right module `N` is flat if `N ⊗_A I → N ⊗_A A` is injective for every finitely generated
left ideal `I`. -/
theorem balancedFlat_mulOpposite_of_injective_lTensor {N : Type v} [AddCommGroup N]
    [Module Aᵐᵒᵖ N] (h : ∀ I : Ideal A, I.FG → Function.Injective (lTensor ℤ N I.subtype)) :
    BalancedFlat Aᵐᵒᵖ N := by
  refine (balancedFlat_iff_equational_criterion Aᵐᵒᵖ N).mpr fun {n a x} hx ↦ ?_
  have hsum : ∑ j, tmul ℤ A (x j) (unop (a j)) = 0 := by
    have hj (j : Fin n) : tmul ℤ A (x j) (unop (a j)) = tmul ℤ A (a j • x j) 1 := by
      rw [← op_unop (a j), balance, unop_op, smul_eq_mul, mul_one]
    simp only [hj, ← sum_tmul, hx, zero_tmul]
  obtain ⟨r, b, z, hz, hb⟩ := (sum_tmul_eq_zero_iff_of_injective_lTensor
    (h _ (Submodule.fg_span (Set.finite_range _)))).mp hsum
  refine ⟨r, fun j i ↦ op (b i j), z, hz, fun i ↦ ?_⟩
  rw [← unop_inj]
  simpa using hb i

/-- **Vanishing criterion for tensors with a flat right module.** If `N` is flat, then
`∑ j, x j ⊗ m j = 0` in `N ⊗_A M` if and only if `x j = ∑ i, z i · b i j` for some `z i ∈ N` and
coefficients with `∑ j, b i j • m j = 0`. The `m j` need not generate `M`. -/
theorem BalancedFlat.sum_tmul_eq_zero_iff [BalancedFlat Aᵐᵒᵖ N] {M : Type u} [AddCommGroup M]
    [Module A M] {ι : Type*} [Fintype ι] {m : ι → M} {x : ι → N} :
    ∑ j, tmul ℤ A (x j) (m j) = 0 ↔ ∃ (r : ℕ) (b : Fin r → ι → A) (z : Fin r → N),
      (∀ j, x j = ∑ i, op (b i j) • z i) ∧ ∀ i, ∑ j, b i j • m j = 0 :=
  sum_tmul_eq_zero_iff_of_injective_lTensor
    (BalancedFlat.injective_lTensor (Submodule.injective_subtype _))

/-- Let `N` be a right `R`-module which is flat over `A`, for a ring homomorphism `i : A →+* R`, and
let `P` be a divisible group. Then biadditive maps to `P` balanced along `i` extend from `N × L` to
`N × M`, for every submodule `L` of a left `R`-module `M`. -/
theorem BalancedFlat.exists_isBalancedAlong_extension [BalancedFlat Aᵐᵒᵖ N] {R : Type*} [Ring R]
    [Module Rᵐᵒᵖ N] {i : A →+* R} (hN : ∀ (a : A) (n : N), op a • n = op (i a) • n)
    {P : Type*} [AddCommGroup P] [IsDivisibleBy P ℕ] {M : Type u} [AddCommGroup M] [Module R M]
    (L : Submodule R M) {φ : N →+ L →+ P} (hφ : φ.IsBalancedAlong i) :
    ∃ ψ : N →+ M →+ P, ψ.IsBalancedAlong i ∧ ∀ n (l : L), ψ n l = φ n l := by
  let _ : Module A M := Module.compHom M i
  let _ : Module A L := Module.compHom L i
  let ι : L →ₗ[A] M := { L.subtype with map_smul' := fun _ _ ↦ rfl }
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_isDivisibleBy P).extension_property_addMonoidHom
    (lTensor ℤ N ι).toAddMonoidHom (BalancedFlat.injective_lTensor L.injective_subtype)
    (liftAddHom φ fun a n l ↦ by rw [hN]; exact hφ a n l)
  refine ⟨curryAddHom χ, isBalancedAlong_curryAddHom hN (fun _ _ ↦ rfl) χ, fun n l ↦ ?_⟩
  have := DFunLike.congr_fun hχ (tmul ℤ A n l)
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, lTensor_tmul, liftAddHom_tmul] at this
  exact (curryAddHom_apply χ n (l : M)).trans this

/-- A right `A`-module `N` is flat if balanced biadditive maps `N × L → ℚ ⧸ ℤ` extend to `N × A` for
every finitely generated left ideal `L` of `A`. -/
theorem balancedFlat_mulOpposite_of_exists_extension {N : Type v} [AddCommGroup N] [Module Aᵐᵒᵖ N]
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
    liftAddHom ψ fun a n l ↦ hψ a n l
  have hψ' (n : N) (l : L) : ψ' (lTensor ℤ N L.subtype (tmul ℤ A n l)) = χ (tmul ℤ A n l) := by
    rw [lTensor_tmul, liftAddHom_tmul]
    exact (hψχ n l).trans (curryAddHom_apply χ n l)
  exact ⟨ψ', addHom_ext hψ'⟩

end Module

/-- Let `A` be left noetherian and let `N i` be flat right `A`-modules. For every left `A`-module
`M`, the map `(∏ i, N i) ⊗_A M → ∏ i, (N i ⊗_A M)` is injective: an element all of whose components
vanish is zero. -/
theorem BalancedTensorProduct.eq_zero_of_forall_rTensor_proj_eq_zero [IsNoetherianRing A]
    {ι : Type*} {N : ι → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module Aᵐᵒᵖ (N i)]
    [∀ i, Module.BalancedFlat Aᵐᵒᵖ (N i)] {M : Type u} [AddCommGroup M] [Module A M]
    {z : BalancedTensorProduct ℤ A (∀ i, N i) M}
    (h : ∀ i, rTensor ℤ M (LinearMap.proj (R := Aᵐᵒᵖ) (φ := N) i) z = 0) : z = 0 := by
  obtain ⟨n, x, m, rfl⟩ := exists_eq_sum_tmul z
  -- Trivialize each component over common generators `k` of the relations between the `m j`.
  obtain ⟨r, k, hk⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination A m)))
  have hmem (b : Fin n → A) : b ∈ Submodule.span A (Set.range k) ↔ ∑ j, b j • m j = 0 := by
    rw [hk, LinearMap.mem_ker, Fintype.linearCombination_apply]
  have hsol (i : ι) : ∃ y : Fin r → N i, ∀ j, x j i = ∑ s, op (k s j) • y s := by
    obtain ⟨l, b, y, hy, hb⟩ := Module.BalancedFlat.sum_tmul_eq_zero_iff.mp
      (show ∑ j, tmul ℤ A (x j i) (m j) = 0 by simpa using h i)
    exact exists_forall_eq_sum_op_smul_of_mem_span hy fun t ↦ (hmem _).mpr (hb t)
  choose y hy using hsol
  exact sum_tmul_eq_zero_of_eq_sum (b := k) (z := fun s i ↦ y i s)
    (fun j ↦ funext fun i ↦ by simp [hy i j])
    fun s ↦ (hmem _).mp (Submodule.subset_span ⟨s, rfl⟩)

end TauCeti
