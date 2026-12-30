/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Separation by irreducible representations

The kernel of a semisimple representation is the intersection of the kernels of its
irreducible subrepresentations. Applied to the regular representation, this produces a
finite-dimensional irreducible representation detecting any specified nonidentity element.
We give it in coordinates so that the carrier universe is independent of the group.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- An element acts trivially on a semisimple representation exactly when it acts trivially
on every irreducible subrepresentation. -/
theorem ker_eq_iInf_ker_of_isSemisimpleRepresentation (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] :
    ρ.ker = ⨅ S : {S : Subrepresentation ρ // IsAtom S}, S.val.toRepresentation.ker := by
  ext g
  rw [Subgroup.mem_iInf, MonoidHom.mem_ker]
  constructor
  · intro h S
    exact MonoidHom.mem_ker.mpr (LinearMap.ext fun v ↦
      Subrepresentation.toRepresentation_apply_coe.mpr (by simp [h]))
  · intro h
    have htop : (⊤ : Submodule k V) ≤ LinearMap.ker (ρ g - 1) := by
      rw [← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).mp inferInstance]
      refine iSup_le fun S v hv ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact Subrepresentation.toRepresentation_apply_coe.mp
        (LinearMap.congr_fun (MonoidHom.mem_ker.mp (h S)) ⟨v, hv⟩)
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (eq_top_iff.mpr htop))

/-- Over a field in which the group order is nonzero, the irreducible representations of
a finite group separate every nonidentity element from the identity. -/
theorem exists_isIrreducible_apply_ne_one (k : Type*) [Field k] [Finite G]
    [NeZero (Nat.card G : k)] {g : G} (hg : g ≠ 1) :
    ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible ∧ ρ g ≠ 1 := by
  have h : g ∉ (leftRegular k G).ker := by
    intro h
    have he := LinearMap.congr_fun (MonoidHom.mem_ker.mp h) (MonoidAlgebra.single 1 1)
    apply hg
    apply MonoidAlgebra.of_injective (R := k)
    simpa [leftRegular, MonoidAlgebra.of_apply] using he
  rw [ker_eq_iInf_ker_of_isSemisimpleRepresentation, Subgroup.mem_iInf, not_forall] at h
  obtain ⟨S, hS⟩ := h
  let σ := S.val.toRepresentation
  let e := Module.finBasis k S.val.toSubmodule |>.equivFun
  refine ⟨_, σ.transport e, isIrreducible_of_linearEquiv e ?_
    (isIrreducible_toRepresentation_of_isAtom S.property), ?_⟩
  · intro x v
    simp [transport_apply, σ]
  · rw [ne_eq, ← MonoidHom.mem_ker, ← (σ.transportEquiv e).ker_eq]
    exact hS

end Representation
