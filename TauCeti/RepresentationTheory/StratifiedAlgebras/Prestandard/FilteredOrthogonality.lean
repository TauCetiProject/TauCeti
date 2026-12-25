/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic

/-!
# Positive Ext vanishing for standard and proper costandard flags

Under prestandard stratification, positive Ext vanishing for individual factors
extends to arbitrary finite flags of standards and proper costandards.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {M N : ModuleCat.{v} R}
  {s r : Set I}

variable {E : I → ModuleCat.{v} R}
variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}
  [∀ k, Injective (E k)]

variable [HasExt.{t} (ModuleCat.{v} R)]

namespace IsPrestandardlyStratified

/-- Standard flags are left orthogonal in every positive degree to flags
by proper costandards. Neither set of labels has to be an order ideal. -/
theorem ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects
    (h : IsPrestandardlyStratified D) (hι : ∀ k, IsEssentialMono (ι k))
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι r) N)
    {n : ℕ} (x : Ext.{t} M N (n + 1)) : x = 0 :=
  ext_eq_zero_of_hasFiniteFlag_standardObjects hM hN
    (fun _ _ _ ↦ h.ext_standardQuotient_properCostandard_eq_zero hι) x

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
