/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.PermutationCoproduct
public import TauCeti.RepresentationTheory.Rep.Ihom
public import TauCeti.CategoryTheory.Monoidal.Closed.Products

/-!
# The internal hom of a permutation representation

The internal hom out of a permutation representation is the product over its orbits.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.MulAction _root_.Rep

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

/-- The restriction of linear maps from `k[X]` to the orbit of `x`. -/
def orbitRestrict (M : Rep.{u} k G) (x : X) :
    (Rep.ihom (Rep.ofMulAction k G X)).obj M ⟶
      (Rep.ihom (Rep.ofMulAction k G (orbit G x))).obj M :=
  (MonoidalClosed.pre ((TauCeti.MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G) :
    Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X)).app M

/-- Restricting to the orbit preserves evaluation at its representative. -/
@[simp]
theorem orbitRestrict_hom_apply (M : Rep.{u} k G) (x : X) (ℓ : MonoidAlgebra k X →ₗ[k] M) :
    DFunLike.coe (F := MonoidAlgebra k (orbit G x) →ₗ[k] M) ((M.orbitRestrict x).hom ℓ)
      (MonoidAlgebra.single ⟨x, mem_orbit_self x⟩ 1) = ℓ (MonoidAlgebra.single x 1) := by
  let F : Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X :=
    (TauCeti.MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G)
  have hF : F.hom (MonoidAlgebra.single (⟨x, mem_orbit_self x⟩ : orbit G x) 1) =
      MonoidAlgebra.single x 1 :=
    ((TauCeti.MulAction.orbitInclusion G x).toRepRes_hom_single
      (φ := MonoidHom.id G) _ (1 : k)).trans
      congr(MonoidAlgebra.single
        $(TauCeti.MulAction.orbitInclusion_apply G x ⟨x, mem_orbit_self x⟩) 1)
  exact (pre_app_hom_apply F M ℓ _).trans (congrArg ℓ hF)

variable {ι : Type u} {x : ι → X} (M : Rep.{u} k G)
  (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X))

/-- `Hom(k[X], M)` is the product of the representations `Hom(k[G • x i], M)`. -/
def isLimitIhomOrbitFan :
    IsLimit (Fan.mk ((Rep.ihom (Rep.ofMulAction k G X)).obj M) fun i ↦ M.orbitRestrict (x i)) :=
  (TauCeti.isColimitOrbitCofan k hx).isLimitFanPre M

end Rep
