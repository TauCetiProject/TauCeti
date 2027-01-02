/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.IdealFiltration
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Quotient.Kernel
import TauCeti.RingTheory.QuotSMulTop

/-!
# The kernel of a surjection onto a module with flat reductions

Let `K` be an ideal of a commutative ring `A` and `π : F → M` a surjective linear map. Assume that
`M ⧸ K ^ n M` is flat over `A ⧸ K ^ n` for every `n`, that `F` is `K`-adically separated, and that
`ker π` is `K`-adically precomplete. Then the `K`-adic topology of `F` induces that of `ker π`, in
the strong form `ker π ∩ K ^ n F = K ^ n (ker π)`, and if the reductions of `F` are flat, so are
those of `ker π`.

For finitely generated `K`, complete `F` and separated `M`, the kernel is complete by
`LinearMap.isAdicComplete_ker`. So complete modules with flat reductions can be resolved by
completed free modules without leaving this class of modules. No noetherian hypothesis is made; over
a noetherian ring such modules are flat, by
`Module.Flat.of_forall_flat_quotient_pow_of_isAdicComplete`.

## Main results

* `LinearMap.ker_inf_pow_smul_top_eq`: `ker π ∩ K ^ n F = K ^ n (ker π)`.
* `LinearMap.flat_quotient_pow_smul_top_ker`: the reductions of the kernel are flat.

Adapted from LogPrismatic (https://github.com/NicolasDiaz-WahlMath/LogPrismatic, Apache 2.0) by the
same authors.
-/

public section

open Module

namespace LinearMap

variable {A : Type*} [CommRing A] {K : Ideal A} {F M : Type*} [AddCommGroup F] [Module A F]
  [AddCommGroup M] [Module A M] {π : F →ₗ[A] M} [IsHausdorff K F] [IsPrecomplete K (ker π)]
  [∀ n, Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M))]

/-- **The kernel of a surjection onto a module with flat reductions has the induced topology**:
`ker π ∩ K ^ n F = K ^ n (ker π)`, if `F` is separated and `ker π` is precomplete. Over the ring `A`
itself, for `M` flat, this is `LinearMap.ker_inf_smul_top_eq_smul_of_flat`. -/
theorem ker_inf_pow_smul_top_eq (hπ : Function.Surjective π) (n : ℕ) :
    ker π ⊓ K ^ n • ⊤ = K ^ n • ker π := by
  let J (m : ℕ) : Submodule A (ker π) := (K ^ m • (⊤ : Submodule A F)).comap (ker π).subtype
  have hle (m : ℕ) : K ^ m • (⊤ : Submodule A (ker π)) ≤ J m :=
    Submodule.smul_top_le_comap_smul_top _ _
  have hJ : (K ^ n • (⊤ : Submodule A F)).comap (ker π).subtype = K ^ n • ⊤ := by
    refine Submodule.eq_pow_smul_top_of_sup_succ_of_adicCompletion K J (fun m ↦ le_antisymm
      (sup_le (hle m) (Submodule.comap_mono (Submodule.smul_mono_left
        (Ideal.pow_le_pow_right m.le_succ)))) fun x hx ↦ ?_) (fun a ha ↦ ?_) n
    · obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.mp
        (ker_inf_smul_top_le_sup hπ _ (K ^ (m + 1)) ⟨x.property, hx⟩)
      refine Submodule.mem_sup.mpr ⟨⟨u, Submodule.smul_le_right hu⟩,
        (Submodule.mem_smul_top_iff _ _ _).mpr hu, x - ⟨u, Submodule.smul_le_right hu⟩, ?_,
        add_sub_cancel _ _⟩
      simpa [J, ← h] using hw
    · -- `a` comes from an element of `ker π` lying in every `K ^ m F`.
      obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective K (ker π) a
      have hx : x = 0 := Subtype.ext <| IsHausdorff.haus' (I := K) _ fun m ↦ SModEq.zero.mpr <| by
        obtain ⟨y, hy, hyx⟩ := ha m
        have h := (Submodule.Quotient.eq _).mp hyx
        exact (Submodule.sub_mem_iff_right (J m) hy).mp (hle m h)
      rw [hx, map_zero]
  rw [← Submodule.map_comap_subtype, hJ, Submodule.map_smul'', Submodule.map_subtype_top]

/-- **The reductions of the kernel are flat** if those of `F` are. -/
theorem flat_quotient_pow_smul_top_ker (hπ : Function.Surjective π) (n : ℕ)
    [Flat (A ⧸ K ^ n) (F ⧸ K ^ n • (⊤ : Submodule A F))] :
    Flat (A ⧸ K ^ n) (ker π ⧸ K ^ n • (⊤ : Submodule A (ker π))) := by
  refine ((K ^ n).mapQSMulTop_exact (exact_subtype_ker_map π)
    hπ).flat_left_of_injective_of_surjective ?_ ((K ^ n).mapQSMulTop_surjective hπ)
  have h : Function.Injective (Submodule.mapQ _ _ (ker π).subtype
      (Submodule.smul_top_le_comap_smul_top (K ^ n) _)) :=
    (Submodule.mapQ_injective_iff _ _ _ _).mpr fun x hx ↦ (Submodule.mem_smul_top_iff _ _ _).mpr <|
      (ker_inf_pow_smul_top_eq hπ n).le ⟨x.property, hx⟩
  refine fun x y hxy ↦ h ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simpa using hxy

end LinearMap
