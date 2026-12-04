/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Completion
public import TauCeti.RingTheory.DividedPowers.AdicCompletion
public import TauCeti.RingTheory.DividedPowers.Topology
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Divided powers on the completed principal Fontaine envelope

The ordinary `p`-adic completion of the principal envelope carries continuous divided powers
on the extension of `J₀ + pD`. This ideal is open and closed. The operations extend the original
divided powers and remain compatible with the canonical powers of `(p)` in `ℤ_[p]`.

The closure of the distinguished ideal `J₀` is a sub-divided-power ideal and therefore also
carries divided powers. For Fontaine data, `J₀` in the uncompleted envelope `D` is the kernel
of the Fontaine augmentation, as proved in
`TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Quotient`. The larger ideal `J₀ + pD`
also contains `p`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.2.
-/

public section

open DividedPowers Ideal Topology

namespace TauCeti.periodPDEnvelopeCompletion

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℤ_[p] A] (ξ : A)

local notation "D" => periodPDEnvelope p A ξ
local notation "Dhat" => periodPDEnvelopeCompletion p A ξ
local notation "ι" => algebraMap D Dhat
local notation "γ" => periodPDEnvelope.dividedPowers p A ξ

/-- The completed divided-power ideal, the extension of `J₀ + pD`. -/
noncomputable def pdIdeal : Ideal Dhat := (periodPDEnvelope.pdIdeal p A ξ).map ι

/-- Membership in the completed divided-power ideal means membership in the extended ideal. -/
theorem pdIdeal_def : pdIdeal p A ξ = (periodPDEnvelope.pdIdeal p A ξ).map ι := (rfl)

/-- The completed divided-power ideal contains `p`. -/
@[simp]
theorem natCast_mem_pdIdeal : (p : Dhat) ∈ pdIdeal p A ξ := by
  simpa only [pdIdeal_def, map_natCast] using
    Ideal.mem_map_of_mem ι (periodPDEnvelope.natCast_mem_pdIdeal p A ξ)

/-- The completed divided-power ideal is open in the `p`-adic topology. -/
theorem isOpen_pdIdeal : IsOpen (pdIdeal p A ξ : Set Dhat) := by
  have hle : Ideal.span {(p : Dhat)} ≤ pdIdeal p A ξ :=
    (Ideal.span_singleton_le_iff_mem _).mpr (natCast_mem_pdIdeal p A ξ)
  have hopen : IsOpen (Ideal.span {(p : Dhat)} : Set Dhat) := by
    simpa only [pow_one] using (isAdic_iff.mp (isAdic p A ξ)).1 1
  exact AddSubgroup.isOpen_mono (H₁ := (Ideal.span {(p : Dhat)}).toAddSubgroup)
    (H₂ := (pdIdeal p A ξ).toAddSubgroup) hle hopen

/-- The completed divided-power ideal is closed in the `p`-adic topology. -/
theorem isClosed_pdIdeal : IsClosed (pdIdeal p A ξ : Set Dhat) :=
  (pdIdeal p A ξ).toAddSubgroup.isClosed_of_isOpen (isOpen_pdIdeal p A ξ)

/-- Divided powers on the completed principal envelope, obtained by taking compatible
divided powers modulo `p^e`. -/
noncomputable def dividedPowers : DividedPowers (pdIdeal p A ξ) :=
  (γ).adicCompletion (periodPDEnvelope.isSubDPIdeal_span_singleton_natCast p A ξ)
    (Submodule.fg_span_singleton _)

/-- The canonical map from the principal envelope to its completion preserves divided powers. -/
theorem isDPMorphism_algebraMap_completion : (γ).IsDPMorphism (dividedPowers p A ξ) ι :=
  (γ).isDPMorphism_adicCompletion (periodPDEnvelope.isSubDPIdeal_span_singleton_natCast p A ξ)
    (Submodule.fg_span_singleton _)

/-- The completed divided powers agree with the uncompleted powers on their original domain. -/
@[simp]
theorem dividedPowers_dpow_algebraMap_of_mem {x : D} (hx : x ∈ periodPDEnvelope.pdIdeal p A ξ)
    (n : ℕ) : (dividedPowers p A ξ).dpow n (ι x) = ι ((γ).dpow n x) :=
  (isDPMorphism_algebraMap_completion p A ξ).dpow_comp x hx

/-- A completed divided power can be reduced modulo `p^e` using any representative
in the uncompleted divided-power ideal. -/
theorem evalₐ_dividedPowers_dpow {x : Dhat} (hx : x ∈ pdIdeal p A ξ) {e : ℕ} {a : D}
    (ha : a ∈ periodPDEnvelope.pdIdeal p A ξ)
    (hax : AdicCompletion.evalₐ (Ideal.span {(p : D)}) e x =
      Ideal.Quotient.mk ((Ideal.span {(p : D)}) ^ e) a) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {(p : D)}) e ((dividedPowers p A ξ).dpow n x) =
      Ideal.Quotient.mk ((Ideal.span {(p : D)}) ^ e) ((γ).dpow n a) :=
  (γ).evalₐ_adicCompletion_dpow (periodPDEnvelope.isSubDPIdeal_span_singleton_natCast p A ξ)
    (Submodule.fg_span_singleton _) hx ha hax n

/-- The divided powers of `ξ` in the completion are the images of `ξ^n/n!`. -/
@[simp]
theorem dividedPowers_dpow_algebraMap (n : ℕ) :
    (dividedPowers p A ξ).dpow n (algebraMap A Dhat ξ) =
      ι (periodPDEnvelope.dp p A ξ n) := by
  rw [IsScalarTower.algebraMap_apply A D Dhat, dividedPowers_dpow_algebraMap_of_mem p A ξ
    (periodPDEnvelope.xiIdeal_le_pdIdeal p A ξ (periodPDEnvelope.algebraMap_mem_xiIdeal p A ξ)),
    periodPDEnvelope.dividedPowers_dpow_algebraMap]

/-- Each divided-power operation is continuous on the completed divided-power ideal. -/
theorem continuous_dividedPowers_dpow (n : ℕ) :
    Continuous (fun x : pdIdeal p A ξ ↦ (dividedPowers p A ξ).dpow n x) := by
  apply (γ).continuous_adicCompletion_dpow
  simpa only [Ideal.map_span_natCast] using isAdic p A ξ

/-- The algebra map from `ℤ_[p]` to the completed envelope preserves the canonical
divided powers of `(p)`. -/
theorem isDPMorphism_algebraMap :
    (PadicInt.dividedPowers p).IsDPMorphism (dividedPowers p A ξ) (algebraMap ℤ_[p] Dhat) := by
  have h := (isDPMorphism_algebraMap_completion p A ξ).comp _
    (periodPDEnvelope.isDPMorphism_algebraMap p A ξ)
  simpa only [← IsScalarTower.algebraMap_eq ℤ_[p] D Dhat] using h

/-- The closure of the extended positive divided powers of `ξ`. -/
noncomputable def closedXiIdeal : Ideal Dhat := ((periodPDEnvelope.xiIdeal p A ξ).map ι).closure

/-- The distinguished closed ideal is the closure of the extended ideal `J₀`. -/
theorem closedXiIdeal_def :
    closedXiIdeal p A ξ = ((periodPDEnvelope.xiIdeal p A ξ).map ι).closure := (rfl)

/-- The distinguished ideal in the completion is closed. -/
theorem isClosed_closedXiIdeal : IsClosed (closedXiIdeal p A ξ : Set Dhat) := by
  rw [closedXiIdeal_def, Ideal.coe_closure]
  exact isClosed_closure

/-- The canonical map sends the original distinguished ideal into its closure. -/
@[simp]
theorem algebraMap_mem_closedXiIdeal_of_mem {x : D}
    (hx : x ∈ periodPDEnvelope.xiIdeal p A ξ) : ι x ∈ closedXiIdeal p A ξ := by
  rw [closedXiIdeal_def]
  exact subset_closure (Ideal.mem_map_of_mem ι hx)

/-- The image of `ξ` belongs to the closed distinguished ideal. -/
@[simp]
theorem algebraMap_mem_closedXiIdeal : algebraMap A Dhat ξ ∈ closedXiIdeal p A ξ := by
  rw [IsScalarTower.algebraMap_apply A D Dhat]
  exact algebraMap_mem_closedXiIdeal_of_mem p A ξ (periodPDEnvelope.algebraMap_mem_xiIdeal p A ξ)

/-- The closed distinguished ideal is stable under the completed divided powers. -/
theorem isSubDPIdeal_closedXiIdeal :
    (dividedPowers p A ξ).IsSubDPIdeal (closedXiIdeal p A ξ) := by
  have h := DividedPowers.isSubDPIdeal_map_of_isSubDPIdeal
    (isDPMorphism_algebraMap_completion p A ξ)
    (periodPDEnvelope.isSubDPIdeal_xiIdeal p A ξ)
  exact h.closure (isClosed_pdIdeal p A ξ) fun n ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_dividedPowers_dpow p A ξ n)

/-- The closed distinguished ideal is contained in the completed divided-power ideal. -/
theorem closedXiIdeal_le_pdIdeal : closedXiIdeal p A ξ ≤ pdIdeal p A ξ :=
  (isSubDPIdeal_closedXiIdeal p A ξ).isSubideal

/-- The divided powers on the closed distinguished ideal of the completed envelope. -/
noncomputable def closedXiIdealDividedPowers : DividedPowers (closedXiIdeal p A ξ) := by
  classical
  exact (isSubDPIdeal_closedXiIdeal p A ξ).dividedPowers (dividedPowers p A ξ)

/-- On the closed distinguished ideal, the restricted powers are the completed powers. -/
theorem closedXiIdealDividedPowers_dpow {x : Dhat} (hx : x ∈ closedXiIdeal p A ξ) (n : ℕ) :
    (closedXiIdealDividedPowers p A ξ).dpow n x = (dividedPowers p A ξ).dpow n x := by
  classical
  exact DividedPowers.IsSubDPIdeal.dpow_eq_of_mem _ _ hx

/-- The powers on the closed distinguished ideal extend the original distinguished powers. -/
@[simp]
theorem closedXiIdealDividedPowers_dpow_algebraMap_of_mem {x : D}
    (hx : x ∈ periodPDEnvelope.xiIdeal p A ξ) (n : ℕ) :
    (closedXiIdealDividedPowers p A ξ).dpow n (ι x) =
      ι ((periodPDEnvelope.xiIdealDividedPowers p A ξ).dpow n x) := by
  rw [closedXiIdealDividedPowers_dpow p A ξ (algebraMap_mem_closedXiIdeal_of_mem p A ξ hx),
    dividedPowers_dpow_algebraMap_of_mem p A ξ (periodPDEnvelope.xiIdeal_le_pdIdeal p A ξ hx),
    periodPDEnvelope.xiIdealDividedPowers_dpow p A ξ n hx]

/-- The divided powers of `ξ` in the closed distinguished ideal are the images of `ξ^n/n!`. -/
@[simp]
theorem closedXiIdealDividedPowers_dpow_algebraMap (n : ℕ) :
    (closedXiIdealDividedPowers p A ξ).dpow n (algebraMap A Dhat ξ) =
      ι (periodPDEnvelope.dp p A ξ n) := by
  rw [IsScalarTower.algebraMap_apply A D Dhat,
    closedXiIdealDividedPowers_dpow_algebraMap_of_mem p A ξ
      (periodPDEnvelope.algebraMap_mem_xiIdeal p A ξ),
    periodPDEnvelope.xiIdealDividedPowers_dpow_algebraMap]

end TauCeti.periodPDEnvelopeCompletion
