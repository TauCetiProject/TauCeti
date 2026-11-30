/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback.Basic
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg.Basic

/-!
# General linear groups over coefficient pullbacks

The general linear group's gluing equivalence over ring pullbacks applies to Artinian
coefficient pullbacks. Its inverse commutes with the coefficient projections, which jointly
determine an invertible matrix.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.Deformation.ArtinLocalAlg

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {n : Type*} [Fintype n] [DecidableEq n]
  {A₁ A₂ B : ArtinLocalAlg Λ k} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
  (hg : Function.Surjective g.hom.left.hom)

local notation "P" => ArtinLocalAlg.pullback f g hg
local notation "p₁" => pullbackFst f g hg
local notation "p₂" => pullbackSnd f g hg
local notation "fRing" => (f.hom.left.hom : A₁.obj.left →+* B.obj.left)
local notation "gRing" => (g.hom.left.hom : A₂.obj.left →+* B.obj.left)

/-- A pair belongs to the compatible-pair subgroup of `RingHom.pullbackGLEquiv` exactly when
its images under the coefficient general linear group maps agree. -/
theorem mem_pullbackGLEquiv_eqLocus (a : GL n A₁.obj.left × GL n A₂.obj.left) :
    a ∈ ((Units.map ((fRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.fst (GL n A₁.obj.left) (GL n A₂.obj.left))).eqLocus
      ((Units.map ((gRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.snd (GL n A₁.obj.left) (GL n A₂.obj.left))) ↔
      GeneralLinearGroup.map fRing a.1 = GeneralLinearGroup.map gRing a.2 := by
  rw [GeneralLinearGroup.map.eq_def fRing, GeneralLinearGroup.map.eq_def gRing]
  exact MonoidHom.mem_eqLocusM

/-- The first coefficient projection of a glued invertible matrix is its first component. -/
@[simp]
theorem map_pullbackFst_pullbackGLEquiv_symm
    (a : ((Units.map ((fRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.fst (GL n A₁.obj.left) (GL n A₂.obj.left))).eqLocus
      ((Units.map ((gRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.snd (GL n A₁.obj.left) (GL n A₂.obj.left)))) :
    GeneralLinearGroup.map ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left)
        ((RingHom.pullbackGLEquiv fRing gRing n).symm a) = a.val.1 := by
  rw [GeneralLinearGroup.map.eq_def ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left),
    pullbackFst_toRingHom]
  exact RingHom.unitsMap_pullbackFst_pullbackGLEquiv_symm _ _ a

/-- The second coefficient projection of a glued invertible matrix is its second component. -/
@[simp]
theorem map_pullbackSnd_pullbackGLEquiv_symm
    (a : ((Units.map ((fRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.fst (GL n A₁.obj.left) (GL n A₂.obj.left))).eqLocus
      ((Units.map ((gRing).mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.snd (GL n A₁.obj.left) (GL n A₂.obj.left)))) :
    GeneralLinearGroup.map ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left)
        ((RingHom.pullbackGLEquiv fRing gRing n).symm a) = a.val.2 := by
  rw [GeneralLinearGroup.map.eq_def ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left),
    pullbackSnd_toRingHom]
  exact RingHom.unitsMap_pullbackSnd_pullbackGLEquiv_symm _ _ a

/-- The two coefficient projections jointly determine an invertible matrix. -/
theorem pullbackGL_ext {a b : GL n (P).obj.left}
    (h₁ : GeneralLinearGroup.map ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left) a =
      GeneralLinearGroup.map ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left) b)
    (h₂ : GeneralLinearGroup.map ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left) a =
      GeneralLinearGroup.map ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left) b) : a = b := by
  rw [GeneralLinearGroup.map.eq_def ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left),
    pullbackFst_toRingHom] at h₁
  rw [GeneralLinearGroup.map.eq_def ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left),
    pullbackSnd_toRingHom] at h₂
  exact RingHom.pullbackGL_ext _ _ h₁ h₂

end TauCeti.Deformation.ArtinLocalAlg
