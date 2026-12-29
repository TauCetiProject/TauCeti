/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
public import TauCeti.RepresentationTheory.GaloisGerb.Category

/-!
# Gerb representations with trivial Galois group

When the quotient is trivial, the band inclusion is an isomorphism. The character
of each weight then determines the entire action, even if the band points do not
separate weights. In particular this applies to the extension of a field by itself.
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

/-- Act on the summand of weight `x` by evaluating the band point at `x`. -/
def weightAction (a : E) : M →ₗ[K] M :=
  DirectSum.toModule K X M (fun x ↦
    (S.inlEquivOfSubsingleton.symm a (.ofAdd x) : K) • (G.piece x).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := G.piece)).toLinearMap

/-- On one piece the diagonal operator is scalar multiplication. -/
theorem weightAction_apply_of_mem (a : E) {x : X} {m : M} (hm : m ∈ G.piece x) :
    weightAction S G a m = (S.inlEquivOfSubsingleton.symm a (.ofAdd x) : K) • m := by
  simp only [weightAction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (ℳ := G.piece) hm,
    ← DirectSum.lof_eq_of K X (fun i ↦ G.piece i), DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.subtype_apply]

/-- The diagonal operators form a distributive action of the extension group. -/
@[expose, instance_reducible] def weightDistribMulAction : DistribMulAction E M where
  smul a m := weightAction S G a m
  one_smul m := by
    have h : weightAction S G 1 = LinearMap.id := by
      apply G.linearMap_ext
      intro x u hu
      simp [weightAction_apply_of_mem S G 1 hu]
    exact LinearMap.congr_fun h m
  mul_smul a b m := by
    have h : weightAction S G (a * b) = weightAction S G a ∘ₗ weightAction S G b := by
      apply G.linearMap_ext
      intro x u hu
      rw [LinearMap.comp_apply, weightAction_apply_of_mem S G b hu, map_smul,
        weightAction_apply_of_mem S G a hu, weightAction_apply_of_mem S G (a * b) hu]
      rw [map_mul, mul_apply, Units.val_mul, mul_smul, smul_comm]
    exact LinearMap.congr_fun h m
  smul_zero a := map_zero (weightAction S G a)
  smul_add a := map_add (weightAction S G a)

/-- Equip a finite-dimensional graded space with its gerb representation. -/
@[expose] def ofGrading (rho : Representation ℤ (K ≃ₐ[F] K) X) [Module.Finite K M] :
    GerbRep S rho := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI := weightDistribMulAction S G
  letI : SMulDistribClass E K M := ⟨fun a c m ↦ by
    have hc : a • c = c := by
      -- Expose the pulled-back action so the quotient equality can rewrite it.
      change S.rightHom a c = c
      rw [Subsingleton.elim (S.rightHom a) 1, AlgEquiv.one_apply]
    rw [hc]
    exact map_smul (weightAction S G a) c m⟩
  refine ⟨EquivariantModuleCat.of K E M, inferInstance, G, ?_, ?_⟩
  · intro x d m hm
    -- The operator formula needs the linear map beneath the bundled action.
    change weightAction S G (S.inl d) m = (d (.ofAdd x) : K) • m
    rw [weightAction_apply_of_mem S G (S.inl d) hm, inlEquivOfSubsingleton_symm_inl]
  · intro a x m hm
    rw [Subsingleton.elim (S.rightHom a) 1, map_one, one_apply_eq_self]
    -- The bundled action reduces to the linear operator on the original carrier.
    change weightAction S G a m ∈ G.piece x
    rw [weightAction_apply_of_mem S G a hm]
    exact (G.piece x).smul_mem _ hm

variable {S} {rho : Representation ℤ (K ≃ₐ[F] K) X}

/-- Every action compatible with the weights agrees with the action built from the grading. -/
theorem smul_eq_weightAction (V : GerbRep S rho) (a : E) (m : V.toEquivariant) :
    a • m = weightAction S V.grading a m := by
  induction m using DirectSum.Decomposition.inductionOn V.grading.piece with
  | zero => rw [smul_zero, map_zero]
  | add u v hu hv => rw [smul_add, map_add, hu, hv]
  | @homogeneous x u =>
    rw [weightAction_apply_of_mem S V.grading a u.prop]
    simpa only [inl_inlEquivOfSubsingleton_symm] using
      V.inl_smul x (S.inlEquivOfSubsingleton.symm a) u u.prop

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
    induction m using DirectSum.Decomposition.inductionOn V.grading.piece with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
    | @homogeneous x u =>
      rw [V.inl_smul x d u u.prop, map_smul, W.inl_smul x d _ (g.prop x u.prop)]
  exact ⟨fun g ↦ ⟨g.hom.hom, g.mapsTo⟩, lift, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The forward equivalence retains the underlying linear map. -/
@[simp]
theorem homEquivGraded_apply (g : V ⟶ W) :
    letI := MulSemiringAction.compHom K S.rightHom
    (homEquivGraded V W g).val = g.hom.hom := (rfl)

end GroupExtension.GerbRep
