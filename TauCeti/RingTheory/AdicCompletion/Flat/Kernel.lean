/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.QuotSMulTop

/-!
# The kernel of a surjection onto a complete module with flat reductions

Let `K` be a finitely generated ideal of a commutative ring `A` and `π : F → M` a linear map from a
`K`-adically complete module to a `K`-adically separated one. Then `ker π` is `K`-adically complete
(`LinearMap.isAdicComplete_ker`).

Assume now that `π` is surjective and that `M ⧸ K ^ n M` is flat over `A ⧸ K ^ n` for every `n`.
Then the `K`-adic topology of `F` induces that of `ker π`, in the strong form
`ker π ∩ K ^ n F = K ^ n (ker π)`, and if the reductions of `F` are flat, so are those of `ker π`.
So complete modules with flat reductions can be resolved by completed free modules without leaving
this class of modules. No noetherian hypothesis is made; over a noetherian ring such modules are
flat, by `Module.Flat.of_forall_flat_quotient_pow_of_isAdicComplete`.

## Main results

* `LinearMap.isAdicComplete_ker`: the kernel of a linear map from a complete module to a separated
  one is complete.
* `LinearMap.ker_inf_pow_smul_top_eq`: `ker π ∩ K ^ n F = K ^ n (ker π)`.
* `LinearMap.flat_quotient_pow_smul_top_ker`: the reductions of the kernel are flat.
-/

public section

open Module TauCeti

namespace LinearMap

variable {A : Type*} [CommRing A] {K : Ideal A} {F M : Type*} [AddCommGroup F] [Module A F]
  [AddCommGroup M] [Module A M] {π : F →ₗ[A] M}

/-- **The kernel of a linear map from a complete module to a separated one is complete.** It is
derived complete, as the kernel of a map from a derived complete module to a separated one. -/
theorem isAdicComplete_ker (hK : K.FG) [IsAdicComplete K F] [IsHausdorff K M] :
    IsAdicComplete K (ker π) :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff hK).mpr
    ⟨IsDerivedComplete.of_isAdicComplete.ker_of_telescope_injective (fun _ hf ↦
      have := IsHausdorff.of_le (M := M) (K.span_singleton_le_iff_mem.mpr hf)
      telescope_injective_of_isHausdorff) π, inferInstance⟩

/-- If `M ⧸ J' M` is flat over `A ⧸ J'`, then `ker π ∩ J F` lies in `J (ker π) + J' F`. This is
`LinearMap.ker_inf_smul_top_eq_smul_of_flat` for the reduction of `π` modulo `J'`. -/
private theorem ker_inf_smul_top_le_sup (hπ : Function.Surjective π) (J J' : Ideal A)
    [Flat (A ⧸ J') (M ⧸ J' • (⊤ : Submodule A M))] :
    ker π ⊓ J • ⊤ ≤ J • ker π ⊔ J' • ⊤ := by
  let q := (J' • (⊤ : Submodule A F)).mkQ
  have hker : (ker (J'.mapQSMulTop π)).restrictScalars A = (ker π).map q := by
    ext y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    refine (J'.mapQSMulTop_exact (exact_subtype_ker_map π) hπ _).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      exact ⟨z, z.property, (J'.mapQSMulTop_mk _ z).symm.trans hz⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨Submodule.Quotient.mk ⟨z, hz⟩, (J'.mapQSMulTop_mk _ _).trans h⟩
  have h := congrArg (Submodule.restrictScalars A) (ker_inf_smul_top_eq_smul_of_flat
    (J.map (algebraMap A (A ⧸ J'))) _ (J'.mapQSMulTop_surjective hπ))
  rw [Submodule.restrictScalars_inf, Ideal.smul_restrictScalars, Ideal.smul_restrictScalars, hker,
    Submodule.restrictScalars_top, ← Submodule.map_smul''] at h
  intro x hx
  have hx' : q x ∈ (J • ker π).map q := h ▸
    ⟨Submodule.mem_map_of_mem hx.1, Submodule.smul_top_le_comap_smul_top J q hx.2⟩
  rwa [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm] at hx'

variable [IsAdicComplete K F] [IsHausdorff K M]

section

variable [∀ n, Flat (A ⧸ K ^ n) (M ⧸ K ^ n • (⊤ : Submodule A M))]

/-- **The kernel of a surjection onto a module with flat reductions has the induced topology**:
`ker π ∩ K ^ n F = K ^ n (ker π)`. Here `F` is complete and `M` is separated. Over the ring `A`
itself, for `M` flat, this is `LinearMap.ker_inf_smul_top_eq_smul_of_flat`. -/
theorem ker_inf_pow_smul_top_eq (hK : K.FG) (hπ : Function.Surjective π) (n : ℕ) :
    ker π ⊓ K ^ n • ⊤ = K ^ n • ker π := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf Submodule.smul_le_right
    (Submodule.smul_mono le_rfl le_top))
  have := isAdicComplete_ker (π := π) hK
  -- One step: an element of `ker π ∩ K ^ m F` is in `K ^ m (ker π)`, up to `ker π ∩ K ^ (m + 1) F`.
  have hstep (m : ℕ) (x : ker π) (hx : (x : F) ∈ K ^ m • (⊤ : Submodule A F)) :
      ∃ u ∈ K ^ m • (⊤ : Submodule A (ker π)),
        ((x - u : ker π) : F) ∈ K ^ (m + 1) • (⊤ : Submodule A F) := by
    obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.mp
      (ker_inf_smul_top_le_sup hπ _ (K ^ (m + 1)) ⟨x.property, hx⟩)
    refine ⟨⟨u, Submodule.smul_le_right hu⟩, (Submodule.mem_smul_top_iff _ _ _).mpr hu, ?_⟩
    simpa [← h] using hw
  choose! u hu hxu using hstep
  -- The remainders, and their differences from `x`, which form a Cauchy sequence in `ker π`.
  let R : ℕ → ker π := fun i ↦ Nat.rec ⟨x, hx.1⟩ (fun i y ↦ y - u (n + i) y) i
  have hR (i : ℕ) : (ker π).subtype (R i) ∈ K ^ (n + i) • (⊤ : Submodule A F) := by
    induction i with
    | zero => exact hx.2
    | succ i ih => exact hxu _ _ ih
  have hS (i : ℕ) : R i - R (i + 1) ∈ K ^ (n + i) • (⊤ : Submodule A (ker π)) := by
    rw [show R i - R (i + 1) = u (n + i) (R i) from sub_sub_cancel _ _]
    exact hu _ _ (hR i)
  have hmono {P : Type _} [AddCommGroup P] [Module A P] {i j : ℕ} (h : i ≤ j) :
      K ^ j • (⊤ : Submodule A P) ≤ K ^ i • ⊤ := Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hS' (i : ℕ) : R 0 - R i ∈ K ^ n • (⊤ : Submodule A (ker π)) := by
    induction i with
    | zero => simp
    | succ i ih => simpa using add_mem ih (hmono (Nat.le_add_right n i) (hS i))
  -- The sequence converges to `x`, so the remainders tend to zero in `ker π`.
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := K)
    (u := fun i ↦ R 0 - R i) fun i ↦ by simpa using hmono (Nat.le_add_left i n) (hS i)
  have hL' : R 0 = L := by
    refine Subtype.ext (sub_eq_zero.mp (IsHausdorff.haus' (I := K) _ fun i ↦ SModEq.zero.mpr ?_))
    convert add_mem (hmono (Nat.le_add_left i n) (hR i))
      (Submodule.smul_top_le_comap_smul_top _ (ker π).subtype (hL i)) using 1
    simp only [Submodule.subtype_apply, Submodule.coe_sub]
    abel
  have h := add_mem (hS' n) (neg_mem (hL n))
  rw [← hL'] at h
  exact (Submodule.mem_smul_top_iff _ _ (R 0)).mp (by simpa using h)

/-- **The reductions of the kernel are flat** if those of `F` are. -/
theorem flat_quotient_pow_smul_top_ker (hK : K.FG) (hπ : Function.Surjective π) (n : ℕ)
    [Flat (A ⧸ K ^ n) (F ⧸ K ^ n • (⊤ : Submodule A F))] :
    Flat (A ⧸ K ^ n) (ker π ⧸ K ^ n • (⊤ : Submodule A (ker π))) := by
  refine ((K ^ n).mapQSMulTop_exact (exact_subtype_ker_map π)
    hπ).flat_left_of_injective_of_surjective ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
      ((K ^ n).mapQSMulTop_surjective hπ)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Ideal.mapQSMulTop_mk, Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, ← ker_inf_pow_smul_top_eq hK hπ]
  exact ⟨x.property, hx⟩

end

end LinearMap
