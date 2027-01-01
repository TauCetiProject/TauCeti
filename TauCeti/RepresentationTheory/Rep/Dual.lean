/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Dual

/-!
# Contragredient duality for representations

Dualizing an equivariant linear map gives an equivariant map in the reverse direction.
These maps supply contragredient functors on categories of representations. For a representation
on a reflexive module, evaluation identifies the representation with its double dual, naturally
in the representation; for example, this applies to representations on finite projective
modules. The contragredient may also be twisted by a character of the group (`Rep.twistedDual`); the
Tate dual `V^∨(1)` is the twist by the cyclotomic character.

Let `S` be a normal subgroup of `G` whose order is invertible in the coefficients. Then the
contragredient twisted by a character of `G ⧸ S` commutes with the functor of `S`-invariants
(`Rep.quotientToInvariantsTwistedDualIso`).
-/

/- The constructions below use Mathlib's `Representation.dual` and `LinearMap.dualMap` for the
contragredient action and the transpose, and `Representation.dualDualEquiv`, built from Mathlib's
`Module.evalEquiv`, for double-dual evaluation. -/

public section

open CategoryTheory

namespace Rep

universe u v w

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- The contragredient representation on the linear dual of the underlying module. -/
abbrev dual (V : Rep.{w} R G) : Rep.{max u w} R G := Rep.of V.ρ.dual

/-- Evaluation is an equivariant map into the double contragredient. -/
def doubleDualEval (V : Rep.{max u w} R G) : V ⟶ V.dual.dual :=
  Rep.ofHom ⟨Module.Dual.eval R V, fun g ↦ by
    ext x φ
    simp [Representation.dual_apply, Module.Dual.transpose_apply]⟩

/-- Double-dual evaluation applies the dual vector to the given vector. -/
@[simp↓]
theorem doubleDualEval_hom_apply (V : Rep.{max u w} R G) (x : V) (φ : Module.Dual R V) :
    V.doubleDualEval.hom x φ = φ x :=
  (rfl)

/-- The transpose of an equivariant map, with the contragredient actions on both duals. -/
def dualMap {V W : Rep.{w} R G} (f : V ⟶ W) :
    W.dual ⟶ V.dual :=
  Rep.ofHom f.hom.dualMap

@[simp]
theorem dualMap_hom_apply {V W : Rep.{w} R G} (f : V ⟶ W)
    (φ : Module.Dual R W) (x : V) :
    (dualMap f).hom φ x = φ (f.hom x) := by
  simp [dualMap]

/-- Evaluation into the double dual commutes with equivariant maps. -/
@[reassoc]
theorem doubleDualEval_naturality {V W : Rep.{max u w} R G} (f : V ⟶ W) :
    f ≫ W.doubleDualEval = V.doubleDualEval ≫ dualMap (dualMap f) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  simpa only [Rep.hom_comp_toLinearMap, doubleDualEval, dualMap, Rep.hom_ofHom,
    Representation.IntertwiningMap.toLinearMap_dualMap] using
    (Module.Dual.eval_naturality f.hom.toLinearMap).symm

/-- Transposing the identity representation morphism gives the identity. -/
@[simp]
theorem dualMap_id (V : Rep.{w} R G) : dualMap (𝟙 V) = 𝟙 V.dual := by
  simp [dualMap]

/-- Transposing a composite reverses the order of its factors. -/
@[simp]
theorem dualMap_comp {U V W : Rep.{w} R G} (f : U ⟶ V) (g : V ⟶ W) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  simp [dualMap]

/-- Transposing a transport morphism reverses the transport on dual representations. -/
@[simp]
theorem dualMap_eqToHom {V W : Rep.{w} R G} (h : V = W) :
    dualMap (eqToHom h) = eqToHom (congrArg dual h.symm) := by
  subst h
  simp

/-- Evaluation identifies a representation on a reflexive module with its double dual. -/
noncomputable def doubleDualIso (V : Rep.{max u w} R G) [Module.IsReflexive R V] :
    V ≅ V.dual.dual :=
  Rep.mkIso V.ρ.dualDualEquiv

/-- The forward map of the double-dual isomorphism is evaluation. -/
@[simp]
theorem doubleDualIso_hom (V : Rep.{max u w} R G) [Module.IsReflexive R V] :
    V.doubleDualIso.hom = V.doubleDualEval := by
  ext x φ
  rw [doubleDualIso, Rep.mkIso_hom_hom_toLinearMap, Representation.Equiv.coe_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  exact (V.ρ.dualDualEquiv_apply x φ).trans (V.doubleDualEval_hom_apply x φ).symm

-- Try the pointwise rule before simp rewrites the forward map to doubleDualEval.
/-- The double-dual isomorphism applies the dual vector to the given vector. -/
@[simp↓]
theorem doubleDualIso_hom_apply (V : Rep.{max u w} R G) [Module.IsReflexive R V]
    (x : V) (φ : Module.Dual R V) :
    (doubleDualIso V).hom.hom x φ = φ x := by
  rw [doubleDualIso_hom, doubleDualEval_hom_apply]

/-- Evaluation into the double dual is natural on reflexive representations. -/
@[reassoc]
theorem doubleDualIso_naturality {V W : Rep.{max u w} R G}
    [Module.IsReflexive R V] [Module.IsReflexive R W] (f : V ⟶ W) :
    f ≫ (doubleDualIso W).hom = (doubleDualIso V).hom ≫ dualMap (dualMap f) := by
  simpa only [doubleDualIso_hom] using doubleDualEval_naturality f

/-- The contragredient representation twisted by a character `χ : G →* Rˣ`: the element `g` acts on
a linear form `n` by `χ g • n ∘ g⁻¹`. -/
abbrev twistedDual (χ : G →* Rˣ) (V : Rep.{w} R G) : Rep.{max u w} R G :=
  Rep.of (V.ρ.dual.charTwist χ)

/-- The transpose of an equivariant map, for the contragredient actions twisted by `χ`. -/
def twistedDualMap (χ : G →* Rˣ) {V W : Rep.{w} R G} (f : V ⟶ W) :
    twistedDual χ W ⟶ twistedDual χ V :=
  Rep.ofHom (Representation.IntertwiningMap.charTwistLinearEquiv χ f.hom.dualMap)

@[simp]
theorem twistedDualMap_hom_apply (χ : G →* Rˣ) {V W : Rep.{w} R G} (f : V ⟶ W)
    (φ : Module.Dual R W) (x : V) :
    (twistedDualMap χ f).hom φ x = φ (f.hom x) := by
  simp [twistedDualMap]

@[simp]
theorem twistedDualMap_id (χ : G →* Rˣ) (V : Rep.{w} R G) :
    twistedDualMap χ (𝟙 V) = 𝟙 (twistedDual χ V) := by
  ext φ x
  -- A term, since `φ` has the type `twistedDual χ V`, which is `Module.Dual R V` only by unfolding;
  -- this blocks `rw` and `simp` with `twistedDualMap_hom_apply`. The next proof is a term for the
  -- same reason.
  exact twistedDualMap_hom_apply χ (𝟙 V) φ x

@[simp]
theorem twistedDualMap_comp (χ : G →* Rˣ) {U V W : Rep.{w} R G} (f : U ⟶ V) (g : V ⟶ W) :
    twistedDualMap χ (f ≫ g) = twistedDualMap χ g ≫ twistedDualMap χ f := by
  ext φ x
  exact (twistedDualMap_hom_apply χ (f ≫ g) φ x).trans <|
    ((twistedDualMap_hom_apply χ f _ x).trans (twistedDualMap_hom_apply χ g φ _)).symm

section Invariants

variable (S : Subgroup G) [S.Normal]

private theorem invariants_twistedDual_comp_subtype (χ : G ⧸ S →* Rˣ) (V : Rep.{w} R G) :
    Representation.invariants ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype) =
      (Representation.dual (V.ρ.comp S.subtype)).invariants := by
  have hS : S ≤ (χ.comp (QuotientGroup.mk' S)).ker := fun s hs ↦ by
    simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff s).2 hs]
  rw [Rep.of_ρ, Representation.charTwist_comp_subtype_of_le_ker _ _ hS, Representation.dual_comp]

variable (hS : IsUnit (Nat.card S : R)) (χ : G ⧸ S →* Rˣ)

/-- **The twisted contragredient commutes with invariants.** Let `S` be a normal subgroup of
`G` whose order is invertible in `R`, and let `χ` be a character of `G ⧸ S`. Restriction of linear
forms to `V^S` identifies the `S`-invariants of `V^∨(χ)` with `(V^S)^∨(χ)`, as representations of
`G ⧸ S`. -/
noncomputable def quotientToInvariantsTwistedDualIso (V : Rep.{w} R G) :
    (twistedDual (χ.comp (QuotientGroup.mk' S)) V).quotientToInvariants S ≅
      twistedDual χ (V.quotientToInvariants S) :=
  Rep.mkIso <| .mk ((LinearEquiv.ofEq _ _ (invariants_twistedDual_comp_subtype S χ V)).trans
    (Representation.dualInvariantsEquivOfIsUnit hS (V.ρ.comp S.subtype))) fun g ↦ by
      induction g using QuotientGroup.induction_on with | H g => ?_
      ext ψ v
      -- The steps are terms, since the carriers of `quotientToInvariants` and `twistedDual` are the
      -- invariants and the linear dual only by unfolding. So `rw` does not find
      -- `dualInvariantsEquivOfIsUnit_apply`, and `simp` does not close the goal.
      refine (Representation.dualInvariantsEquivOfIsUnit_apply hS (V.ρ.comp S.subtype) _ v).trans ?_
      have h := Representation.dualInvariantsEquivOfIsUnit_apply hS (V.ρ.comp S.subtype)
        (LinearEquiv.ofEq _ _ (invariants_twistedDual_comp_subtype S χ V) ψ)
        (V.ρ.quotientToInvariants S (g⁻¹ : G) v)
      -- Both sides are `χ g • ψ (ρ g⁻¹ v)`: the left side by the definition of the twisted
      -- contragredient action, and the right side by the same definition and `h`.
      exact (LinearMap.congr_fun (Representation.charTwist_apply_apply
          (χ.comp (QuotientGroup.mk' S)) V.ρ.dual g ψ.val) v.val).trans <|
        (congrArg (((χ g : Rˣ) : R) • ·) h.symm).trans
          (LinearMap.congr_fun (Representation.charTwist_apply_apply χ
            (V.quotientToInvariants S).ρ.dual (g : G ⧸ S) _) v).symm

/-- The isomorphism restricts an invariant linear form on `V` to `V^S`. -/
@[simp]
theorem quotientToInvariantsTwistedDualIso_hom_apply (V : Rep.{w} R G)
    (ψ : (twistedDual (χ.comp (QuotientGroup.mk' S)) V).quotientToInvariants S)
    (v : V.quotientToInvariants S) :
    (quotientToInvariantsTwistedDualIso S hS χ V).hom.hom ψ v = ψ.val v.val := by
  simp [quotientToInvariantsTwistedDualIso]

/-- The inverse extends a linear form on `V^S` to an invariant linear form on `V`. -/
@[simp]
theorem quotientToInvariantsTwistedDualIso_inv_apply (V : Rep.{w} R G)
    (φ : twistedDual χ (V.quotientToInvariants S)) (v : V.quotientToInvariants S) :
    ((quotientToInvariantsTwistedDualIso S hS χ V).inv.hom φ).val v.val = φ v := by
  rw [← quotientToInvariantsTwistedDualIso_hom_apply S hS χ V, Rep.hom_inv_apply]

/-- The isomorphism `quotientToInvariantsTwistedDualIso` is natural in the representation. -/
@[reassoc]
theorem quotientToInvariantsTwistedDualIso_hom_naturality {V W : Rep.{w} R G} (f : V ⟶ W) :
    (quotientToInvariantsFunctor R S).map (twistedDualMap (χ.comp (QuotientGroup.mk' S)) f) ≫
        (quotientToInvariantsTwistedDualIso S hS χ V).hom =
      (quotientToInvariantsTwistedDualIso S hS χ W).hom ≫
        twistedDualMap χ ((quotientToInvariantsFunctor R S).map f) := by
  ext ψ v
  -- Both sides are `ψ (f v)`. By definition, a composite of morphisms of `Rep` is applied one
  -- factor after the other, and `(quotientToInvariantsFunctor R S).map f` is the restriction of `f`
  -- to the invariants. The steps are terms, since the type of `ψ` is a submodule of
  -- `Module.Dual R W` only by unfolding `quotientToInvariants` and `twistedDual`; this blocks `rw`
  -- and `simp`.
  refine (quotientToInvariantsTwistedDualIso_hom_apply S hS χ V _ v).trans ?_
  have h := quotientToInvariantsTwistedDualIso_hom_apply S hS χ W ψ
    (((quotientToInvariantsFunctor R S).map f).hom v)
  exact (twistedDualMap_hom_apply _ f ψ.val v.val).trans <| h.symm.trans
    (twistedDualMap_hom_apply χ ((quotientToInvariantsFunctor R S).map f) _ v).symm

end Invariants

end Rep
