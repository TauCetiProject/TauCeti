/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Product
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion.Free
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# Closed subgroups of finite products of p-adic integers

A closed subgroup of a finite power of `ℤ_[p]` is again a finite product of p-adic
integers, and an open subgroup has the full ambient rank. The closed subgroup
classification uses `TauCeti.IsProP.isTopologicallyFinitelyGenerated_of_isClosed` and
`TauCeti.IsProP.exists_continuousMulEquiv_pi_padicInt`. For the open subgroup,
`TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen` identifies the ambient group
with the power indexed by the subgroup's generator rank.

## Main results

* `Subgroup.exists_continuousMulEquiv_pi_padicInt_of_isClosed` and
  `Subgroup.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen`: classification and rank bounds
  for closed and open subgroups of finite powers.
-/

public section

open Multiplicative Module TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {ι : Type u}

namespace Subgroup

/-- A closed subgroup of a finite product of p-adic integers can be identified with a finite
power of the additive group of p-adic integers, of at most the ambient rank. -/
theorem exists_continuousMulEquiv_pi_padicInt_of_isClosed [Finite ι]
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsClosed (H : Set (Multiplicative (ι → ℤ_[p])))) :
    ∃ κ : Type u, Cardinal.mk κ ≤ Cardinal.mk ι ∧
      Nonempty (H ≃ₜ* Multiplicative (κ → ℤ_[p])) := by
  have : IsClosed (H : Set (Multiplicative (ι → ℤ_[p]))) := hH
  have hG := isProP_multiplicative_pi_padicInt p ι
  have hfg := isTopologicallyFinitelyGenerated_multiplicative_pi_padicInt p ι
  obtain ⟨r, ⟨e⟩⟩ := (hG.subgroup H).exists_continuousMulEquiv_pi_padicInt
    (hG.isTopologicallyFinitelyGenerated_of_isClosed hfg hH)
  let σ : Fin r ≃ ULift.{u} (Fin r) := Equiv.ulift.symm
  let eσ := ContinuousLinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ ℤ_[p]) σ
  let e' := e.trans eσ.toContinuousAddEquiv.toMultiplicative
  let f := (TauCeti.ContinuousMonoidHom.subgroupSubtype H).comp e'.symm.toContinuousMonoidHom
  have hf : Function.Injective f := H.subtype_injective.comp e'.symm.injective
  exact ⟨ULift.{u} (Fin r), by simpa using f.lift_cardinalMk_le_of_injective_padicIntPi hf, ⟨e'⟩⟩

/-- An open subgroup of a finite product of p-adic integers is a product of the same rank. -/
theorem nonempty_continuousMulEquiv_pi_padicInt_of_isOpen [Finite ι]
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsOpen (H : Set (Multiplicative (ι → ℤ_[p])))) :
    Nonempty (H ≃ₜ* Multiplicative (ι → ℤ_[p])) := by
  have hclosed := H.isClosed_of_isOpen hH
  have : IsClosed (H : Set (Multiplicative (ι → ℤ_[p]))) := hclosed
  have hG := isProP_multiplicative_pi_padicInt p ι
  have hfg := hG.isTopologicallyFinitelyGenerated_of_isClosed
    (isTopologicallyFinitelyGenerated_multiplicative_pi_padicInt p ι) hclosed
  obtain ⟨eH⟩ := (hG.subgroup H).nonempty_continuousMulEquiv_pi_padicInt hfg
  obtain ⟨eG⟩ := TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen hH (hG.subgroup H) hfg
  exact ⟨eH.trans eG.symm⟩

end Subgroup
