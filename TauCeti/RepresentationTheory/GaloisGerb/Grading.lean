/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Recovering gerb weights from the band action

If points of the band distinguish weights, a vector has weight `x` exactly when
every band element acts on it by evaluation at `x`. Hence band-equivariant
linear maps preserve the grading. Conversely, graded linear maps commute with
the band action even when band points do not distinguish weights.
-/

public section

open DirectSum TauCeti

namespace GroupExtension

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}

namespace GerbModule

/-- For a spanning family with separating band characters, membership is equivalent
to the band eigenvector equations. No direct sum decomposition is needed. -/
theorem mem_iff_forall_inl_smul (M : GerbModule S) (W : X → Submodule K M)
    (hspan : ⨆ x, W x = ⊤)
    (hW : ∀ x d, ∀ v ∈ W x, S.inl d • v = (d (.ofAdd x) : K) • v)
    (hsep : Function.Injective (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦
      (d (.ofAdd x) : K))) (x : X) (v : M) :
    v ∈ W x ↔ ∀ d, S.inl d • v = (d (.ofAdd x) : K) • v := by
  let _ := MulSemiringAction.compHom K S.rightHom
  let f : (Multiplicative X →* Kˣ) → Module.End K M := fun d ↦
    (TauCeti.DistribMulAction.toSemilinearMap K M (S.inl d)).toLinearMapOfCompHom fun a w ↦ by
      rw [MulSemiringAction.toRingHom_apply, MulAction.compHom_smul_def, S.rightHom_inl,
        one_smul]
  have hf (d : Multiplicative X →* Kˣ) (w : M) : f d w = S.inl d • w := by
    simp only [f, LinearMap.coe_toLinearMapOfCompHom,
      TauCeti.DistribMulAction.toSemilinearMap_apply]
  have he := iInf_eigenspace_eq_of_iSup_eq_top f (W := W)
    (g := fun y d ↦ (d (.ofAdd y) : K))
    (fun y w hw ↦ (Submodule.mem_iInf _).mpr fun d ↦
      Module.End.mem_eigenspace_iff.mpr ((hf d w).trans (hW y d w hw)))
    hspan hsep x
  rw [← he, Submodule.mem_iInf]
  simp only [Module.End.mem_eigenspace_iff, hf]

end GerbModule

variable [DecidableEq X]

namespace GerbModule

variable (M : GerbModule S) (G : InternalGrading K M X)
    (hG : ∀ x d, ∀ v ∈ G.piece x, S.inl d • v = (d (.ofAdd x) : K) • v)

include hG

/-- The band acts on each component by the evaluation character of its weight. -/
@[simp] theorem decompose_inl_smul (d : Multiplicative X →* Kˣ) (v : M) (x : X) :
    decompose G.piece (S.inl d • v) x = (d (.ofAdd x) : K) • decompose G.piece v x := by
  have he := map_decompose_shift G.piece G.piece (DistribSMul.toAddMonoidHom M (S.inl d))
    id Function.injective_id (fun y w hw ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, id_eq, hG y d w hw]
      exact (G.piece y).smul_mem _ hw) x v
  simp only [DistribSMul.toAddMonoidHom_apply, id_eq] at he
  apply Subtype.ext
  rw [Submodule.coe_smul]
  exact he.symm.trans (hG x d _ (decompose G.piece v x).property)

variable (hsep : Function.Injective
    (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦ (d (.ofAdd x) : K)))

include hsep in
/-- Separation recovers a piece without assuming that the extension transports weights. -/
theorem mem_piece_iff_forall_inl_smul (x : X) (v : M) :
    v ∈ G.piece x ↔ ∀ d, S.inl d • v = (d (.ofAdd x) : K) • v :=
  mem_iff_forall_inl_smul M G.piece G.isInternal.submodule_iSup_eq_top hG hsep x v

include hsep in
/-- A band-equivariant map between graded modules preserves each weight. -/
theorem mapsTo_piece_of_inl_smul {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    (N : GerbModule T) (H : InternalGrading K N X)
    (hH : ∀ x d, ∀ v ∈ H.piece x, T.inl d • v = (d (.ofAdd x) : K) • v)
    (f : M →ₗ[K] N) (hf : ∀ d v, f (S.inl d • v) = T.inl d • f v) (x : X) :
    Set.MapsTo f (G.piece x) (H.piece x) := by
  intro v hv
  apply (mem_piece_iff_forall_inl_smul N H hH hsep x (f v)).mpr
  intro d
  rw [← hf, hG x d v hv, map_smul]

/-- A linear map preserving the graded pieces commutes with the band action.
The two band-action equations suffice, without separation or weight transport. -/
theorem map_inl_smul_of_mapsTo {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    (N : GerbModule T) (H : InternalGrading K N X)
    (hH : ∀ x d, ∀ v ∈ H.piece x, T.inl d • v = (d (.ofAdd x) : K) • v)
    (f : M →ₗ[K] N) (hf : ∀ x, Set.MapsTo f (G.piece x) (H.piece x))
    (d : Multiplicative X →* Kˣ) (v : M) :
    f (S.inl d • v) = T.inl d • f v := by
  induction v using DirectSum.Decomposition.inductionOn G.piece with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add u v hu hv => simp only [smul_add, map_add, hu, hv]
  | @homogeneous x u =>
    rw [hG x d u u.prop, map_smul, hH x d _ (hf x u.prop)]

end GerbModule

namespace GerbRep

variable {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- The component of a band translate is the corresponding component scaled
by the evaluation character. -/
@[simp] theorem decompose_inl_smul (d : Multiplicative X →* Kˣ) (v : V.toEquivariant) (x : X) :
    decompose V.grading.piece (S.inl d • v) x =
      (d (.ofAdd x) : K) • decompose V.grading.piece v x :=
  GerbModule.decompose_inl_smul V.toEquivariant V.grading V.inl_smul d v x

variable (hsep : Function.Injective
    (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦ (d (.ofAdd x) : K)))

include hsep in
/-- For a separating band, the weight space is the simultaneous eigenspace. -/
theorem mem_piece_iff_forall_inl_smul (x : X) (v : V.toEquivariant) :
    v ∈ V.grading.piece x ↔ ∀ d, S.inl d • v = (d (.ofAdd x) : K) • v :=
  GerbModule.mem_piece_iff_forall_inl_smul V.toEquivariant V.grading V.inl_smul hsep x v

include hsep in
/-- Equivariance for the band alone suffices for a linear map to respect all weights. -/
theorem mapsTo_piece_of_inl_smul {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    {rho' : Representation ℤ (K ≃ₐ[F] K) X} {W : GerbRep T rho'}
    (f : V.toEquivariant →ₗ[K] W.toEquivariant)
    (hf : ∀ d v, f (S.inl d • v) = T.inl d • f v) (x : X) :
    Set.MapsTo f (V.grading.piece x) (W.grading.piece x) :=
  GerbModule.mapsTo_piece_of_inl_smul V.toEquivariant V.grading V.inl_smul hsep
    W.toEquivariant W.grading W.inl_smul f hf x

/-- A graded linear map commutes with the band, even for different extensions and
without any restriction on the Galois group. -/
theorem map_inl_smul_of_mapsTo {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    {rho' : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho) (W : GerbRep T rho')
    (g : V.toEquivariant →ₗ[K] W.toEquivariant)
    (hg : ∀ x, Set.MapsTo g (V.grading.piece x) (W.grading.piece x))
    (d : Multiplicative X →* Kˣ) (m : V.toEquivariant) :
    g (S.inl d • m) = T.inl d • g m :=
  GerbModule.map_inl_smul_of_mapsTo V.toEquivariant V.grading V.inl_smul
    W.toEquivariant W.grading W.inl_smul g hg d m

end GerbRep

end GroupExtension
