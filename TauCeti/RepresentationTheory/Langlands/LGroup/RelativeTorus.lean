/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.GroupTheory.TwistedConjClasses.MonoidHom
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.GroupTheory.SemidirectProduct.TwistedConj

/-!
# From the relative dual torus to classes in the L-group

Let a group `W` act on an affine group `G = Spec H`, and let `D(X) → G` be a homomorphism from the
diagonalizable group with character group `X`, for instance the inclusion of the dual maximal torus
of a reductive group. The points of `D(X)` with values in `K` are the homomorphisms `X →* Kˣ`, by
`TauCeti.DiagonalizableGroup.pointsMulEquiv`. Let `w` be an element of `W` which acts on `D(X)`
through an endomorphism `f` of `X`, so that `w` sends the point `χ` to `χ ∘ f`. The main example is
a lift of Frobenius, when `X` is the cocharacter lattice of a maximal torus of an unramified group.
The *relative torus* is the diagonalizable group whose character group is the subgroup `X ^ f` of
elements fixed by `f`. Its points are the homomorphisms `X ^ f →* Kˣ`.

Assume that `Kˣ` is divisible, for instance that `K` is an algebraically closed field. Then a point
of the relative torus is the restriction of some `χ : X →* Kˣ`. This file shows that the class of
`(χ, w)` in the L-group `G(K) ⋊ W` under conjugation by `G(K)` depends only on the restriction. If
`D(X)` is closed in `G`, then `χ` and `χ'` have the same restriction exactly when `(χ, w)` and
`(χ', w)` are conjugate by a point of `D(X)`: the ambiguity in the lift is twisted conjugacy in the
torus.

This is how a spherical representation of an unramified group determines a class in the L-group. Its
Satake parameter is a point of the relative dual torus, up to the action of the relative Weyl group.
The class of `(χ, w)` does not change under the elements of the Weyl group which have a
representative in `G(K)` fixed by `w`.

Classes of elements over `w` are expressed by the twisted conjugacy classes
`MonoidHom.TwistedConjClasses` of the automorphism of `G(K)` given by `w`. By
`SemidirectProduct.exists_inl_mul_mul_inv_eq_iff` these are the classes under conjugation by `G(K)`.

## Main definitions

* `TauCeti.Langlands.LGroup.relativeTorusClass`: the class attached to a point of the relative
  torus.

## Main results

* `TauCeti.Langlands.LGroup.relativeTorusClass_domRestrict`: the class can be computed from any
  lift.
* `TauCeti.Langlands.LGroup.exists_inl_mul_mul_inv_eq`: two lifts of a point of the relative torus
  are conjugate in the L-group.
* `TauCeti.Langlands.LGroup.exists_mapDomain_conj_eq_iff`: the ambiguity in a lift is twisted
  conjugacy by points of `D(X)`.
* `TauCeti.Langlands.LGroup.relativeTorusClass_comp_fixedSubgroupMap`: invariance under the relative
  Weyl group.
* `TauCeti.Langlands.LGroup.map_mapValue_relativeTorusClass`: compatibility with change of
  coefficients.

## References

* A. Borel, *Automorphic L-functions*, §6.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, arXiv:1009.0785v3, §2.2.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup
open MonoidHom (TwistedConjClasses)

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {w : W} {f : X →* X}
  (hf : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  {K : Type*} [CommRing K] [Algebra k K]

include hf in
/-- If `w` acts on `D(X)` through the endomorphism `f` of the character group, then it sends the
point `χ : X →* Kˣ` of `D(X)` to `χ ∘ f`. -/
theorem pointsAction_mapDomain_pointsMulEquiv_symm (χ : X →* Kˣ) :
    pointsAction σ K w (π.mapDomain (pointsMulEquiv.symm χ)) =
      π.mapDomain (pointsMulEquiv.symm (χ.comp f)) := by
  rw [pointsAction_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hf,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← pointsMap_pointsMulEquiv_symm_apply, pointsMap]

variable [IsRootableBy Kˣ ℕ]

include hf in
/-- **The ambiguity in a lift from the relative torus.** Let `D(X)` be closed in `G`. Two points `χ`
and `χ'` of `D(X)` agree on the elements of `X` fixed by `f` exactly when `χ = y * χ' * w(y)⁻¹` in
`G(K)` for some point `y` of `D(X)`. -/
theorem exists_mapDomain_conj_eq_iff (hπ : Function.Surjective π) {χ χ' : X →* Kˣ} :
    (∃ y : X →* Kˣ, π.mapDomain (pointsMulEquiv.symm y) * π.mapDomain (pointsMulEquiv.symm χ') *
        (pointsAction σ K w (π.mapDomain (pointsMulEquiv.symm y)))⁻¹ =
          π.mapDomain (pointsMulEquiv.symm χ)) ↔
      χ.domRestrict (fixedSubgroup f) = χ'.domRestrict (fixedSubgroup f) := by
  simp only [pointsAction_mapDomain_pointsMulEquiv_symm hf, ← map_inv, ← map_mul,
    (π.mapDomain_injective_of_surjective hπ).eq_iff, EmbeddingLike.apply_eq_iff_eq]
  refine (TwistedConjClasses.mk_eq_mk_iff
    (σ := (MonoidHom.compHom' f : (X →* Kˣ) →* (X →* Kˣ)))).symm.trans ?_
  rw [MonoidHom.mk_compHom'_eq_mk_iff, MonoidHom.ext_iff]
  simp

/-- **The class in the L-group of a point of the relative torus.** Let `w` act on `D(X)` through the
endomorphism `f` of the character group. The class of `t : X ^ f →* Kˣ` is the class of `(χ, w)`
under conjugation by `G(K)`, for any `χ : X →* Kˣ` which restricts to `t`. It is a twisted conjugacy
class of the automorphism of `G(K)` given by `w`. -/
def relativeTorusClass (t : fixedSubgroup f →* Kˣ) :
    (pointsAction σ K w).toMonoidHom.TwistedConjClasses :=
  .map (π.mapDomain.comp pointsMulEquiv.symm.toMonoidHom)
    (MonoidHom.ext fun χ ↦ (pointsAction_mapDomain_pointsMulEquiv_symm hf χ).symm)
    ((MonoidHom.compHom'ClassesMulEquiv f).symm t)

/-- **Independence of the lift.** The class of the restriction of `χ : X →* Kˣ` to the relative
torus is the class of the point `χ` of `D(X)`. -/
@[simp]
theorem relativeTorusClass_domRestrict (χ : X →* Kˣ) :
    relativeTorusClass hf (χ.domRestrict (fixedSubgroup f)) =
      .mk _ (π.mapDomain (pointsMulEquiv.symm χ)) := by
  rw [relativeTorusClass, MonoidHom.compHom'ClassesMulEquiv_symm_domRestrict,
    TwistedConjClasses.map_mk]
  rfl

include hf in
/-- **Lifts of a point of the relative torus are conjugate in the L-group.** If `χ` and `χ'` agree
on the elements of `X` fixed by `f`, then `(χ, w)` and `(χ', w)` are conjugate by an element of
`G(K)`. -/
theorem exists_inl_mul_mul_inv_eq {χ χ' : X →* Kˣ}
    (h : χ.domRestrict (fixedSubgroup f) = χ'.domRestrict (fixedSubgroup f)) :
    ∃ g : WithConv (H →ₐ[k] K),
      (inl g * ⟨π.mapDomain (pointsMulEquiv.symm χ'), w⟩ * (inl g)⁻¹ : LGroup σ K) =
        ⟨π.mapDomain (pointsMulEquiv.symm χ), w⟩ :=
  exists_inl_mul_mul_inv_eq_iff.mpr <| by
    rw [← relativeTorusClass_domRestrict hf, h, relativeTorusClass_domRestrict]

/-- **Invariance under the relative Weyl group.** Let `n` be a point of `G` fixed by `w` which acts
on `D(X)` through an endomorphism `v` of the character group commuting with `f`. Then `t` and
`t ∘ v` have the same class, for every point `t` of the relative torus. -/
theorem relativeTorusClass_comp_fixedSubgroupMap {n : WithConv (H →ₐ[k] K)}
    (hn : pointsAction σ K w n = n) {v : X →* X} (hv : π.ConjugatesBy n v)
    (hvf : v.comp f = f.comp v) (t : fixedSubgroup f →* Kˣ) :
    relativeTorusClass hf (t.comp (v.fixedSubgroupMap hvf)) = relativeTorusClass hf t := by
  obtain ⟨χ, rfl⟩ := MonoidHom.domRestrict_surjective_of_isRootableBy _ t
  have hsub : (χ.domRestrict (fixedSubgroup f)).comp (v.fixedSubgroupMap hvf) =
      (χ.comp v).domRestrict (fixedSubgroup f) := MonoidHom.ext fun x ↦ by simp
  rw [hsub, relativeTorusClass_domRestrict, relativeTorusClass_domRestrict,
    TwistedConjClasses.mk_eq_mk_iff]
  refine ⟨n, ?_⟩
  rw [hv.mul_mapDomain, pointsMap_pointsMulEquiv_symm_apply, MulEquiv.coe_toMonoidHom, hn,
    mul_inv_cancel_right]

/-- **Change of coefficients.** The class of a point of the relative torus is compatible with every
homomorphism `φ : K → K'` of `k`-algebras. For `k = ℤ` this includes every field isomorphism from
`ℂ` to an algebraic closure of `ℚ_p`. -/
theorem map_mapValue_relativeTorusClass {K' : Type*} [CommRing K'] [Algebra k K']
    [IsRootableBy K'ˣ ℕ] (φ : K →ₐ[k] K') (t : fixedSubgroup f →* Kˣ) :
    TwistedConjClasses.map (AlgHom.mapValue φ)
        (MonoidHom.ext fun x ↦ mapValue_pointsAction σ φ w x) (relativeTorusClass hf t) =
      relativeTorusClass hf ((Units.map (φ : K →* K')).comp t) := by
  obtain ⟨χ, rfl⟩ := MonoidHom.domRestrict_surjective_of_isRootableBy _ t
  have hsub : (Units.map (φ : K →* K')).comp (χ.domRestrict (fixedSubgroup f)) =
      ((Units.map (φ : K →* K')).comp χ).domRestrict (fixedSubgroup f) :=
    MonoidHom.ext fun x ↦ by simp
  rw [hsub, relativeTorusClass_domRestrict, relativeTorusClass_domRestrict,
    TwistedConjClasses.map_mk, ← BialgHom.mapDomain_mapValue_apply]
  refine congrArg (fun x ↦ TwistedConjClasses.mk _ (π.mapDomain x)) (pointsMulEquiv.injective ?_)
  rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

end TauCeti.Langlands.LGroup
