/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Comap

/-!
# Tensor products of filtrations by subrepresentations

Let `Fil` and `Fil'` be `ℤ`-indexed families of subrepresentations of `ρ` and `σ`, such as
filtrations. The sums over `a` of the images of `Fil a ⊗ Fil' (n - a)` in `ρ ⊗ σ` are
subrepresentations of `ρ ⊗ σ`, the steps of the tensor product of the two filtrations. No flatness
is needed, because the images of the tensor products are used.

## Main definitions

* `Subrepresentation.tprodFiltration`: the tensor product of two filtrations by subrepresentations.

## Main results

* `Subrepresentation.tprodFiltration_le_iff`: the universal property, a step lies in a
  subrepresentation exactly when the pure tensors of that degree do.
* `Subrepresentation.tmul_mem_tprodFiltration`: degrees of pure tensors add.
* `Subrepresentation.tprodFiltration_mono`: the tensor product of filtrations is increasing.
* `Subrepresentation.tprodFiltration_eq_bot`, `Subrepresentation.tprodFiltration_eq_top`: where it
  starts and ends.
* `Subrepresentation.tprodFiltration_le_comap_tensor`: functoriality.
-/

public section

open scoped TensorProduct

namespace Subrepresentation

variable {K G V W : Type*} [CommSemiring K] [Monoid G] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W] {ρ : Representation K G V} {σ : Representation K G W}

/-- The tensor product of two `ℤ`-indexed filtrations by subrepresentations: its step of degree `n`
is the sum over `a` of the images of `Fil a ⊗ Fil' (n - a)`. -/
def tprodFiltration (Fil : ℤ → Subrepresentation ρ) (Fil' : ℤ → Subrepresentation σ) (n : ℤ) :
    Subrepresentation (ρ.tprod σ) where
  toSubmodule := ⨆ a, Submodule.map₂ (TensorProduct.mk K V W) (Fil a).toSubmodule
    (Fil' (n - a)).toSubmodule
  apply_mem_toSubmodule g x hx := by
    rw [← Submodule.mem_comap]
    refine iSup_le (fun a ↦ Submodule.map₂_le.2 fun v hv w hw ↦ ?_) hx
    exact Submodule.mem_iSup_of_mem a <| Submodule.apply_mem_map₂ _
      ((Fil a).apply_mem_toSubmodule g hv) ((Fil' (n - a)).apply_mem_toSubmodule g hw)

variable {Fil : ℤ → Subrepresentation ρ} {Fil' : ℤ → Subrepresentation σ}

/-- The submodule underlying a step of the tensor product of two filtrations. -/
@[simp]
theorem toSubmodule_tprodFiltration (n : ℤ) :
    (tprodFiltration Fil Fil' n).toSubmodule =
      ⨆ a, Submodule.map₂ (TensorProduct.mk K V W) (Fil a).toSubmodule
        (Fil' (n - a)).toSubmodule :=
  (rfl)

/-- **Universal property.** A step of the tensor product of two filtrations lies in a
subrepresentation `S` exactly when `S` contains the pure tensors whose degrees add up to the degree
of the step. -/
theorem tprodFiltration_le_iff {n : ℤ} {S : Subrepresentation (ρ.tprod σ)} :
    tprodFiltration Fil Fil' n ≤ S ↔
      ∀ a b, a + b = n → ∀ v ∈ Fil a, ∀ w ∈ Fil' b, v ⊗ₜ[K] w ∈ S := by
  simp only [← toSubmodule_le_toSubmodule, toSubmodule_tprodFiltration, iSup_le_iff,
    Submodule.map₂_le, TensorProduct.mk_apply, mem_toSubmodule]
  refine forall_congr' fun a ↦ ⟨fun h b hb ↦ ?_, fun h ↦ h (n - a) (add_sub_cancel a n)⟩
  rwa [← eq_sub_of_add_eq' hb] at h

/-- The pure tensors `v ⊗ w` with `v` in degree `a` and `w` in degree `b` have degree `a + b`. -/
theorem tmul_mem_tprodFiltration {a b : ℤ} {v : V} {w : W} (hv : v ∈ Fil a) (hw : w ∈ Fil' b) :
    v ⊗ₜ[K] w ∈ tprodFiltration Fil Fil' (a + b) :=
  tprodFiltration_le_iff.1 le_rfl a b rfl v hv w hw

/-- The tensor product of two filtrations is increasing if the second filtration is. -/
theorem tprodFiltration_mono (h : Monotone Fil') : Monotone (tprodFiltration Fil Fil') :=
  fun m n hmn ↦ tprodFiltration_le_iff.2 fun a b hab v hv w hw ↦ by
    rw [← add_sub_cancel a n]
    exact tmul_mem_tprodFiltration hv (h (by omega) hw)

/-- If two increasing filtrations vanish in degrees `a` and `b`, their tensor product vanishes in
degrees at most `a + b + 1`. -/
theorem tprodFiltration_eq_bot (h : Monotone Fil) (h' : Monotone Fil') {a b n : ℤ}
    (ha : Fil a = ⊥) (hb : Fil' b = ⊥) (hn : n ≤ a + b + 1) : tprodFiltration Fil Fil' n = ⊥ := by
  refine le_bot_iff.1 (tprodFiltration_le_iff.2 fun c e hce v hv w hw ↦ ?_)
  rw [mem_bot]
  -- One of the two factors of a pure tensor of degree `n` vanishes.
  rcases le_or_gt c a with hc | hc
  · rw [mem_bot.1 (ha.le (h hc hv)), TensorProduct.zero_tmul]
  · rw [mem_bot.1 (hb.le (h' (show e ≤ b by omega) hw)), TensorProduct.tmul_zero]

/-- If two filtrations are everything in degrees `a` and `b`, their tensor product is everything in
degree `a + b`. -/
theorem tprodFiltration_eq_top {a b : ℤ} (ha : Fil a = ⊤) (hb : Fil' b = ⊤) :
    tprodFiltration Fil Fil' (a + b) = ⊤ := by
  rw [← toSubmodule_inj, toSubmodule_top, eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top,
    Submodule.map₂_le]
  exact fun v _ w _ ↦ mem_toSubmodule.2 <|
    tmul_mem_tprodFiltration (ha ▸ mem_top) (hb ▸ mem_top)

/-- **Functoriality.** The tensor product of two intertwining maps that preserve filtrations
preserves the tensor products of the filtrations. -/
theorem tprodFiltration_le_comap_tensor {V' W' : Type*} [AddCommMonoid V'] [Module K V']
    [AddCommMonoid W'] [Module K W'] {ρ' : Representation K G V'} {σ' : Representation K G W'}
    {FilV : ℤ → Subrepresentation ρ'} {FilW : ℤ → Subrepresentation σ'}
    {f : ρ.IntertwiningMap ρ'} {g : σ.IntertwiningMap σ'} (hf : ∀ a, Fil a ≤ (FilV a).comap f)
    (hg : ∀ b, Fil' b ≤ (FilW b).comap g) (n : ℤ) :
    tprodFiltration Fil Fil' n ≤ (tprodFiltration FilV FilW n).comap (f.tensor g) := by
  refine tprodFiltration_le_iff.2 fun a b hab v hv w hw ↦ ?_
  rw [mem_comap, ← hab, Representation.IntertwiningMap.tensor_apply]
  exact tmul_mem_tprodFiltration (mem_comap.1 (hf a hv)) (mem_comap.1 (hg b hw))

end Subrepresentation
