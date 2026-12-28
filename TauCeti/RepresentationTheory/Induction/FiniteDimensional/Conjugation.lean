/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Conjugate
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.InnerConjugation

/-!
# Inducing conjugate finite-dimensional representations

For a finite-index subgroup `H` of `G`, inducing `{}^s A` from `sHs⁻¹` gives the same
representation up to isomorphism as inducing `A` from `H`. We transfer `TauCeti.indConjRepIso`
to the small carriers of `TauCeti.indFDRep` using `TauCeti.indFDRepForgetEquiv`, so the field
and group can live in different universes. For normal `H`, `TauCeti.res_conjFDRep` identifies
the conjugate with `TauCeti.conjNormalFDRep s A` on `H` itself. Thus induction on isomorphism
classes is constant on the conjugation orbits used in Clifford theory.
-/

public section

open CategoryTheory
open scoped Pointwise

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G} [H.FiniteIndex]

/-- Inducing a conjugate representation from the conjugate subgroup gives an isomorphic
finite-dimensional representation of the ambient group. -/
theorem nonempty_iso_indFDRep_conjFDRep (s : G) (A : FDRep k H) :
    Nonempty (indFDRep (conjFDRep s A) ≅ indFDRep A) := by
  let K : Subgroup G := MulAut.conj s • H
  let X := (forget₂ (FDRep k H) (Rep k H)).obj A
  let Y := (forget₂ (FDRep k K) (Rep k K)).obj (conjFDRep s A)
  -- Both actions are on the carrier of `A` by `conjFDRep_V` and `conjRep_V`.
  have hρ : Y.ρ = (conjRep s X).ρ :=
    (FDRep.forget₂_ρ (conjFDRep s A)).trans <| MonoidHom.ext fun x ↦
      (conjFDRep_ρ s A x).trans <|
        (DFunLike.congr_fun (FDRep.forget₂_ρ A).symm _).trans (conjRep_ρ s X x).symm
  let e : Representation.Equiv (Rep.ind K.subtype Y).ρ
      (Rep.ind K.subtype (conjRep s X)).ρ := by
    unfold Rep.ind
    rw [Rep.of_ρ, Rep.of_ρ]
    exact (Representation.Equiv.ofEq hρ).ind K.subtype
  let i : Rep.ind K.subtype (conjRep s X) ≅ Rep.ind H.subtype X := by
    simpa only [Functor.comp_obj, Rep.indFunctor_obj, conjRep] using (indConjRepIso s H).app X
  let toInd {J : Subgroup G} [J.FiniteIndex] (B : FDRep k J) :=
    (Representation.Equiv.ofEq (FDRep.forget₂_ρ (indFDRep B)).symm).trans (indFDRepForgetEquiv B)
  exact nonempty_fdRepIso_iff.mpr
    ⟨(toInd (conjFDRep s A)).trans (e.trans ((Representation.equivOfIso i).trans (toInd A).symm))⟩

/-- Conjugating a representation of a normal finite-index subgroup does not change its
induction up to isomorphism. -/
theorem nonempty_iso_indFDRep_conjNormalFDRep [H.Normal] (s : G) (A : FDRep k H) :
    Nonempty (indFDRep (conjNormalFDRep s A) ≅ indFDRep A) := by
  -- `res_conjFDRep` transports along the subgroup equality; this does not change induction.
  have hind {K : Subgroup G} [K.FiniteIndex] (h : H = K) (B : FDRep k K) :
      indFDRep ((Action.res (FGModuleCat k) (MulEquiv.subgroupCongr h).toMonoidHom).obj B) =
        indFDRep B := by
    subst K
    have hid : (MulEquiv.subgroupCongr (rfl : H = H)).toMonoidHom = MonoidHom.id H :=
      MonoidHom.ext fun x ↦ Subtype.ext (by simp)
    rw [hid, MonoidHom.actionRes_id, Functor.id_obj]
  rw [← res_conjFDRep, hind]
  exact nonempty_iso_indFDRep_conjFDRep s A

end TauCeti
