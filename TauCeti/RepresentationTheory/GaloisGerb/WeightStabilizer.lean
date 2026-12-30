/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import Mathlib.RepresentationTheory.Stabilizer
import TauCeti.Algebra.GroupAction.QuotientAddGroup

/-!
# The action over the stabilizer of a weight

The preimage of the stabilizer of a weight acts semilinearly on the corresponding
piece of a gerb representation. The band acts through evaluation at that weight.
The instance `instSMulDistribClassPiece` gives semilinearity for the scalar action
pulled back along the extension projection. The functor `pieceFunctor` restricts
gerb morphisms to these pieces.

## References

* `AddSubgroup.restrictDistribMulAction` in
  `TauCeti.Algebra.GroupAction.QuotientAddGroup`.
-/

public section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, v} S rho) (i : X)

local notation "H" =>
  Subgroup.comap (GroupExtension.rightHom S) (Representation.stabilizer rho i)

/-- The extension elements above the stabilizer act on the weight space. -/
instance instDistribMulActionPiece : DistribMulAction H (V.grading.piece i) :=
  (V.grading.piece i).toAddSubgroup.restrictDistribMulAction (G := H) fun a w hw ↦ by
    have ha := Representation.mem_stabilizer.mp (Subgroup.mem_comap.mp a.property)
    rw [Submodule.mem_toAddSubgroup, Subgroup.smul_def]
    simpa only [ha] using V.smul_mem a.val i w hw

/-- The stabilizer preimage acts semilinearly over the action pulled back along `S.rightHom`. -/
instance instSMulDistribClassPiece :
    letI := MulSemiringAction.compHom K S.rightHom
    SMulDistribClass H K (V.grading.piece i) :=
  letI := MulSemiringAction.compHom K S.rightHom
  ⟨fun a c w ↦ Subtype.ext (smul_distrib_smul a.val c w.val)⟩

/-- Inclusion of the weight space intertwines the action with the ambient action. -/
@[simp]
theorem coe_stabilizer_smul (a : H) (w : V.grading.piece i) :
    (a • w).val = a.val • w.val := (rfl)

/-- The band acts on the weight space by the given character. -/
@[simp]
theorem inl_smul_piece (d : Multiplicative X →* Kˣ) (w : V.grading.piece i) :
    (⟨S.inl d, by simp [Subgroup.mem_comap]⟩ : H) • w = (d (.ofAdd i) : K) • w :=
  Subtype.ext (V.inl_smul i d w.val w.property)

variable (S rho)

/-- Take a weight space with the semilinear action above its stabilizer. -/
-- Expose the carrier so that the action and map lemmas apply to vectors of the piece.
@[expose] def pieceFunctor :
    letI := MulSemiringAction.compHom K S.rightHom
    GerbRep.{f, k, x, e, v} S rho ⥤ EquivariantModuleCat K H :=
  letI := MulSemiringAction.compHom K S.rightHom
  { obj := fun V ↦ EquivariantModuleCat.of K H (V.grading.piece i)
    map := fun {V W} f ↦ by
      refine ⟨f.hom.hom.restrict (p := V.grading.piece i) (q := W.grading.piece i)
        (fun _ h ↦ f.mapsTo i h), ?_⟩
      intro a w
      exact Subtype.ext (f.hom.comm a.val w.val) }

/-- The underlying type is the chosen piece. -/
-- A simp rule here would rewrite the types in `pieceFunctor_map_hom_apply` first.
theorem pieceFunctor_obj :
    letI := MulSemiringAction.compHom K S.rightHom
    ((pieceFunctor S rho i).obj V : Type v) = V.grading.piece i := (rfl)

/-- The map on a weight space agrees with the original morphism on vectors. -/
@[simp]
theorem pieceFunctor_map_hom_apply {V W : GerbRep.{f, k, x, e, v} S rho}
    (f : V ⟶ W) (w : V.grading.piece i) :
    letI := MulSemiringAction.compHom K S.rightHom
    (((pieceFunctor S rho i).map f).hom w).val = f.hom.hom w.val := (rfl)

end GroupExtension.GerbRep
