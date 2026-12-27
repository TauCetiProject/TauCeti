/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.RingTheory.Length

/-!
# Lengths of subquotients

Let `A` be a ring over a ring `k`, for instance an algebra over a field `k`, and let `P` and `Q` be
submodules of an `A`-module. This file computes with the length over `k` of the subquotient
`Q / (P ∩ Q)` of `A`-modules. The case `k = A` is the usual length.

## Main results

* `Submodule.length_eq_length_inf_add_length_subquotient`: the length of `Q` is the sum of the
  lengths of `P ∩ Q` and `Q / (P ∩ Q)`.
* `Submodule.length_eq_add_length_subquotient`: the case `P ≤ Q`.
* `Submodule.le_of_length_le_length_inf`: if `P` is no longer than `P ∩ Q`, and `P ∩ Q` has finite
  length, then `P ≤ Q`.
* `Submodule.length_quotient_iInf_add_length_quotient_range`: the length of a quotient by a finite
  intersection of submodules, in terms of the quotients by the individual submodules.
* `Submodule.length_quotient_iInf_le_iff_forall_finset`: a bound for the length of the quotient by
  an intersection can be tested on finite subintersections.
-/

public section

namespace Submodule

variable (k : Type*) {A : Type*} [Ring k] [Ring A] [SMul k A] {M : Type*} [AddCommGroup M]
  [Module A M] [Module k M] [IsScalarTower k A M]

/-- The length of `Q` over `k` is the sum of the lengths of `P ∩ Q` and `Q / (P ∩ Q)`. -/
theorem length_eq_length_inf_add_length_subquotient (P Q : Submodule A M) :
    Module.length k Q =
      Module.length k (P ⊓ Q : Submodule A M) + Module.length k (Q.Subquotient P) := by
  rw [inf_comm]
  exact (length_eq_length_add_length_quotient ((P.submoduleOf Q).restrictScalars k)).trans
    (congrArg₂ (· + ·) ((P.submoduleOfEquivInf Q).restrictScalars k).length_eq
      (Quotient.restrictScalarsEquiv k (P.submoduleOf Q)).length_eq)

/-- For `P ≤ Q`, the length of `Q` over `k` is the sum of the lengths of `P` and `Q / P`. -/
theorem length_eq_add_length_subquotient {P Q : Submodule A M} (h : P ≤ Q) :
    Module.length k Q = Module.length k P + Module.length k (Q.Subquotient P) := by
  rw [length_eq_length_inf_add_length_subquotient k P Q, inf_eq_left.mpr h]

/-- If `P` is no longer over `k` than `P ∩ Q`, and `P ∩ Q` has finite length, then `P ≤ Q`. -/
theorem le_of_length_le_length_inf {P Q : Submodule A M}
    (hfin : Module.length k (P ⊓ Q : Submodule A M) ≠ ⊤)
    (hle : Module.length k P ≤ Module.length k (P ⊓ Q : Submodule A M)) : P ≤ Q := by
  have h : (P ⊓ Q).restrictScalars k ≤ P.restrictScalars k := fun _ hx ↦ hx.1
  exact inf_eq_left.mp (restrictScalars_injective k A M
    (eq_of_le_of_length_eq h hfin ((length_mono h).antisymm hle)))

/-- For submodules `P i` of a module and `F ≤ L`, the length of `F / (F ∩ ⋂ i, P i)` and the length
of the cokernel of the diagonal map `F → ∏ i, L / (L ∩ P i)` add up to the length of the product. -/
theorem length_quotient_iInf_add_length_quotient_range {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {κ : Type*} [Fintype κ] {F L : Submodule R M} (P : κ → Submodule R M)
    (hF : F ≤ L) :
    Module.length R (F ⧸ (⨅ i, P i).comap F.subtype) +
      Module.length R ((∀ i, L ⧸ (P i).comap L.subtype) ⧸ LinearMap.range
        (LinearMap.pi fun i ↦ ((P i).comap L.subtype).mkQ ∘ₗ Submodule.inclusion hF)) =
      ∑ i, Module.length R (L ⧸ (P i).comap L.subtype) := by
  set g := LinearMap.pi fun i ↦ ((P i).comap L.subtype).mkQ ∘ₗ Submodule.inclusion hF
  have hker : (⨅ i, P i).comap F.subtype = LinearMap.ker g := by
    ext x
    simp [g, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero]
  rw [((Submodule.quotEquivOfEq _ _ hker).trans g.quotKerEquivRange).length_eq,
    ← Submodule.length_eq_length_add_length_quotient, Module.length_pi_of_fintype]

/-- The length of the quotient by an intersection of submodules is at most `n` exactly when this
holds for all finite subintersections. -/
theorem length_quotient_iInf_le_iff_forall_finset {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {κ : Type*} (P : κ → Submodule R M) (n : ℕ) :
    Module.length R (M ⧸ ⨅ i, P i) ≤ n ↔
      ∀ s : Finset κ, Module.length R (M ⧸ ⨅ i ∈ s, P i) ≤ n := by
  classical
  simp only [Module.length_quotient]
  refine ⟨fun h s ↦ (Order.coheight_anti (iInf_le_iInf₂ ..)).trans h, fun h ↦ ?_⟩
  -- Choose `s` for which the length is largest. Adding an index to `s` does not change the
  -- intersection, which is therefore the whole one.
  obtain ⟨s, hs⟩ : ∃ s : Finset κ, ∀ t : Finset κ,
      Order.coheight (⨅ i ∈ t, P i) ≤ Order.coheight (⨅ i ∈ s, P i) := by
    have hfin : (Set.range fun s : Finset κ ↦ Order.coheight (⨅ i ∈ s, P i)).Finite :=
      ((Set.finite_Iic n).image ((↑) : ℕ → ℕ∞)).subset (Set.range_subset_iff.mpr fun s ↦
        have ⟨k, hk, hkn⟩ := ENat.le_natCast_iff.mp (h s)
        ⟨k, hkn, hk.symm⟩)
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hfin.exists_maximalFor id _ (Set.range_nonempty _)
    exact ⟨s, fun t ↦ (le_total _ _).elim id fun hle ↦ hs ⟨t, rfl⟩ hle⟩
  have hle : ⨅ i ∈ s, P i ≤ ⨅ i, P i := le_iInf fun i ↦ by
    have hins : ⨅ j ∈ insert i s, P j ≤ ⨅ j ∈ s, P j :=
      biInf_mono fun j hj ↦ Finset.mem_insert_of_mem hj
    have heq : ⨅ j ∈ insert i s, P j = ⨅ j ∈ s, P j := hins.eq_of_not_lt fun hlt ↦
      (hs (insert i s)).not_gt (Order.coheight_strictAnti hlt
        ((h _).trans_lt (ENat.natCast_lt_top n)))
    exact heq ▸ iInf₂_le i (Finset.mem_insert_self i s)
  exact (Order.coheight_anti hle).trans (h s)

end Submodule
