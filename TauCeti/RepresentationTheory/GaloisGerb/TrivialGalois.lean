/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
public import TauCeti.LinearAlgebra.End.DiagonalAction
public import TauCeti.RepresentationTheory.GaloisGerb.Category

/-!
# Gerb representations with trivial Galois group

When the quotient is trivial, the band inclusion is an isomorphism. The character
of each weight then determines the entire action, even if the band points do not
separate weights. This includes the case `K = F`.

Gerb representations are then finite-dimensional `X`-graded `K`-spaces.
`ofGrading` builds the representation from the grading, `smul_eq_gradingSMul`
shows that the action is unique, and `homEquivGraded` identifies the morphisms
with graded linear maps.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    [Subsingleton (K ≃ₐ[F] K)] [DecidableEq X]
    {M : Type v} [AddCommGroup M] [Module K M] (G : InternalGrading K M X)

/-- The extension acts diagonally by evaluating each band point at the weights. -/
def gradingSMul : E →* Module.End K M :=
  G.isInternal.diagonalAlgHom.toMonoidHom.comp
    { toFun := fun a x ↦ (S.inlEquivOfSubsingleton.symm a (.ofAdd x) : K)
      map_one' := by
        funext x
        simp only [map_one, one_apply, Units.val_one, Pi.one_apply]
      map_mul' := by
        intro a b
        funext x
        rw [map_mul, mul_apply, Units.val_mul, Pi.mul_apply] }

/-- On one piece the diagonal operator is scalar multiplication. -/
theorem gradingSMul_apply_of_mem (a : E) {x : X} {m : M} (hm : m ∈ G.piece x) :
    gradingSMul S G a m = (S.inlEquivOfSubsingleton.symm a (.ofAdd x) : K) • m :=
  G.isInternal.diagonalAlgHom_apply_of_mem (fun y ↦
    (S.inlEquivOfSubsingleton.symm a (.ofAdd y) : K)) hm

/-- The diagonal operators form a distributive action of the extension group. -/
@[expose, instance_reducible] def gradingDistribMulAction : DistribMulAction E M where
  smul a m := gradingSMul S G a m
  one_smul m := DFunLike.congr_fun (map_one (gradingSMul S G)) m
  mul_smul a b m := DFunLike.congr_fun (map_mul (gradingSMul S G) a b) m
  smul_zero a := map_zero (gradingSMul S G a)
  smul_add a := map_add (gradingSMul S G a)

/-- The bundled scalar action evaluates the diagonal operator. -/
@[simp]
theorem gradingDistribMulAction_smul (a : E) (m : M) :
    letI := gradingDistribMulAction S G
    a • m = gradingSMul S G a m := (rfl)

/-- Equip a finite-dimensional graded space with its gerb representation. -/
@[expose] def ofGrading (rho : Representation ℤ (K ≃ₐ[F] K) X) [Module.Finite K M] :
    GerbRep S rho := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI := gradingDistribMulAction S G
  letI : SMulDistribClass E K M := ⟨fun a c m ↦ by
    rw [MulAction.compHom_smul_def S.rightHom, Subsingleton.elim (S.rightHom a) 1, one_smul,
      gradingDistribMulAction_smul, gradingDistribMulAction_smul, map_smul]⟩
  have act (a : E) (m : EquivariantModuleCat.of K E M) :
      a • m = gradingSMul S G a m := gradingDistribMulAction_smul S G a m
  refine ⟨EquivariantModuleCat.of K E M, inferInstance, G, ?_, ?_⟩
  · intro x d m hm
    rw [act, gradingSMul_apply_of_mem S G (S.inl d) hm, inlEquivOfSubsingleton_symm_inl]
  · intro a x m hm
    rw [Subsingleton.elim (S.rightHom a) 1, map_one, one_apply_eq_self, act,
      gradingSMul_apply_of_mem S G a hm]
    exact (G.piece x).smul_mem _ hm

variable (rho : Representation ℤ (K ≃ₐ[F] K) X)

/-- The constructor retains the given grading. -/
@[simp]
theorem ofGrading_grading [Module.Finite K M] : (ofGrading S G rho).grading = G := (rfl)

/-- The constructed representation acts through the diagonal operator. -/
@[simp]
theorem ofGrading_smul [Module.Finite K M] (a : E) (m : (ofGrading S G rho).toEquivariant) :
    a • m = gradingSMul S G a m := (rfl)

variable {S rho}

/-- Every action compatible with the weights agrees with the action built from the grading. -/
theorem smul_eq_gradingSMul (V : GerbRep S rho) (a : E) (m : V.toEquivariant) :
    a • m = gradingSMul S V.grading a m := by
  induction m using DirectSum.Decomposition.inductionOn V.grading.piece with
  | zero => rw [smul_zero, map_zero]
  | add u v hu hv => rw [smul_add, map_add, hu, hv]
  | @homogeneous x u =>
    rw [gradingSMul_apply_of_mem S V.grading a u.prop]
    simpa only [inl_inlEquivOfSubsingleton_symm] using
      V.inl_smul x (S.inlEquivOfSubsingleton.symm a) u u.prop

omit [Subsingleton (K ≃ₐ[F] K)] in
/-- A graded linear map commutes with the band, even for different extensions and
without any restriction on the Galois group. -/
theorem map_inl_smul_of_mapsTo {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    {rho' : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho) (W : GerbRep T rho')
    (g : V.toEquivariant →ₗ[K] W.toEquivariant)
    (hg : ∀ x, Set.MapsTo g (V.grading.piece x) (W.grading.piece x))
    (d : Multiplicative X →* Kˣ) (m : V.toEquivariant) :
    g (S.inl d • m) = T.inl d • g m := by
  induction m using DirectSum.Decomposition.inductionOn V.grading.piece with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add u v hu hv => simp only [smul_add, map_add, hu, hv]
  | @homogeneous x u =>
    rw [V.inl_smul x d u u.prop, map_smul, W.inl_smul x d _ (hg x u.prop)]

variable (V W : GerbRep.{f, k, x, e, v} S rho)

/-- Forgetting equivariance identifies gerb morphisms with graded linear maps. -/
def homEquivGraded :
    (V ⟶ W) ≃ {g : V.toEquivariant →ₗ[K] W.toEquivariant //
      ∀ x, Set.MapsTo g (V.grading.piece x) (W.grading.piece x)} := by
  letI := MulSemiringAction.compHom K S.rightHom
  let lift : {g : V.toEquivariant →ₗ[K] W.toEquivariant //
      ∀ x, Set.MapsTo g (V.grading.piece x) (W.grading.piece x)} → (V ⟶ W) := by
    intro g
    refine ⟨⟨g.val, ?_⟩, g.prop⟩
    intro a m
    obtain ⟨d, rfl⟩ := S.inl_surjective a
    exact map_inl_smul_of_mapsTo V W g.val g.prop d m
  exact ⟨fun g ↦ ⟨g.hom.hom, g.mapsTo⟩, lift, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The forward equivalence retains the underlying linear map. -/
@[simp]
theorem homEquivGraded_apply (g : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    (homEquivGraded V W g).val = g.hom.hom := (rfl)

/-- Lifting a graded map to a morphism retains its linear map. -/
@[simp]
theorem homEquivGraded_symm_apply_hom_hom
    (g : {g : V.toEquivariant →ₗ[K] W.toEquivariant //
      ∀ x, Set.MapsTo g (V.grading.piece x) (W.grading.piece x)}) :
    letI := MulSemiringAction.compHom K S.rightHom
    ((homEquivGraded V W).symm g).hom.hom = g.val := (rfl)

end GroupExtension.GerbRep
