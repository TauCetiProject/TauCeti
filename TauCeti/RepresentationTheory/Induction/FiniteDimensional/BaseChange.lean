/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.BaseChange

/-!
# Scalar extension of finite-dimensional induction

`FDRep.nonempty_iso_baseChange_indFDRep` transports `Rep.indBaseChangeEquiv` across the
small-carrier comparisons `TauCeti.indFDRepForgetEquiv`. This lets both induced lines and
induced classes in the Grothendieck group use the same isomorphism in every characteristic.
-/

public section

open CategoryTheory TauCeti

universe u v

/-- Extending scalars commutes with induction from a finite-index subgroup, with no
invertibility assumption on the index. The group may live in a different universe. -/
theorem FDRep.nonempty_iso_baseChange_indFDRep {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G : Type v} [Group G] {S : Subgroup G} [S.FiniteIndex] (V : FDRep K S) :
    Nonempty (FDRep.of (Representation.baseChange L (indFDRep V).ρ) ≅
      indFDRep (FDRep.of (Representation.baseChange L V.ρ))) := by
  let A := (forget₂ (FDRep K S) (Rep K S)).obj V
  let W := FDRep.of (Representation.baseChange L V.ρ)
  have hV := congrArg (fun ρ : Representation K S V ↦ ρ.baseChange L) (FDRep.forget₂_ρ V)
  have hW := (FDRep.forget₂_ρ W).trans (FDRep.of_ρ' (Representation.baseChange L V.ρ))
  let e : (A.ρ.baseChange L).Equiv ((forget₂ (FDRep L S) (Rep L S)).obj W).ρ :=
    .ofEq (hV.trans hW.symm)
  let i : (Representation.baseChange L (indFDRep V).ρ).Equiv (indFDRep W).ρ := by
    rw [← FDRep.forget₂_ρ (indFDRep V), ← FDRep.forget₂_ρ (indFDRep W)]
    exact ((indFDRepForgetEquiv V).baseChange L).trans
      ((Rep.indBaseChangeEquiv (A := L) A).trans
        ((e.ind S.subtype).trans (indFDRepForgetEquiv W).symm))
  refine ⟨?_⟩
  simpa only [FDRep.of_ρ_eq_self] using i.toFDRepIso
