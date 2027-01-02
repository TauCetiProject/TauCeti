/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Euler characteristics of standards and proper costandards

For a prestandard stratification, positive extensions from standards to proper
costandards vanish. The Euler characteristic of an admissible pair therefore
measures the Hom space. It vanishes even for distinct labels in the same stratum.
On the diagonal it records the dimension of the endomorphism ring of the simple.
-/

public section

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras.IsPrestandardlyStratified

universe t u v w

variable {A : Type u} [Ring A] {I : Type w} [Preorder I]
  (k : Type*) [Field k] [Algebra k A]
  {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] [HasExt.{t} (ModuleCat.{v} A)]
  (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))

include h hι in
/-- The Euler characteristic of a standard and a proper costandard is supported
on equal labels, with diagonal weight given by the simple endomorphism algebra. -/
theorem extEuler_standardQuotient_properCostandard (i j : I) [Decidable (i = j)]
    (ha : IsEulerAdmissible.{t} k (standardQuotient D.P i) (properCostandard ι j)) :
    extEuler k ha = if i = j then (Module.finrank k (Module.End A (D.L j)) : ℤ) else 0 := by
  have hb : IsExtBoundedBy.{t} (standardQuotient D.P i) (properCostandard ι j) 1 := by
    constructor
    rintro (_ | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    · exact subsingleton_of_forall_eq 0 (h.ext_standardQuotient_properCostandard_eq_zero hι)
  rw [extEuler_eq k ha hb, truncatedExtEuler_succ, truncatedExtEuler_zero,
    (Ext.linearEquiv₀ (R := k) (X := standardQuotient D.P i)
      (Y := properCostandard ι j)).finrank_eq]
  split
  next hij =>
    subst i
    have := (hι j).mono
    rw [(standardProperCostandardHomLinearEquiv ι j k).finrank_eq,
      (ModuleCat.homLinearEquiv (S := k) (M := D.L j) (N := D.L j)).finrank_eq]
    simp
  next hij =>
    have : Subsingleton (standardQuotient D.P i ⟶ properCostandard ι j) :=
      subsingleton_of_forall_eq 0 (hom_standardQuotient_properCostandard_eq_zero
        (fun _ ↦ ⟨ι i, (hι i).mono⟩) (fun _ ↦ inferInstance) (fun _ ↦ ⟨ι j, hι j⟩) hij)
    simp [Module.finrank_zero_of_subsingleton]

end TauCeti.StratifiedAlgebras.IsPrestandardlyStratified
