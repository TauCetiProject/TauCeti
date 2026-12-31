/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.TwistedConjClasses
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple

/-!
# Parameters of characters of twisted invariants

Let `G = Spec H` be an affine group over an algebraically closed field `k`, for example the dual
group of an unramified reductive group over a nonarchimedean local field, and let `σ` be an
endomorphism of `G`, for example the action of a Frobenius element. Let `T = D(X)` be a
diagonalizable closed subgroup on which `σ` acts through the endomorphism `f` of `X`. The group `W`
of `BialgHom.weylGroupOfFixedPoints` acts on the group `X ^ f` of characters fixed by `f`.

The unnormalized Satake transform has values in the invariants of `W` in `k[X ^ f]` for an action
that is twisted by a cocycle `c`. A character `a` of `X ^ f` with `c = a • 1`, such as a pseudoroot
(`TauCeti.IsPseudoroot.eq_smul_one`), turns a character of this algebra of invariants into a
`W`-orbit of characters of `X ^ f`. This file defines the parameter of the character: the
`σ`-conjugacy class in `G(k)` that this orbit gives by `BialgHom.twistedConjClassOfOrbit`. The
parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of the point
`χ` of `T`.

The parameters are the `σ`-conjugacy classes that meet `T(k)`. If `G` is of finite type, `T` is the
centralizer of a cocharacter fixed by `f`, and every element of the Weyl group that commutes with
`f` has a representative fixed by `σ`, then a character is determined by its parameter. For the
trivial cocycle and `a = 1` the algebra is `BialgHom.weylInvariantsOfFixedPoints`, by
`BialgHom.weylInvariantsOfFixedPoints_eq_monoidAlgebraInvariants`.

If `σ` is the action of an element `w` of a group acting on `G`, then `σ`-conjugacy classes are
conjugacy classes over `w` in the L-group. In this form, and if the group acts on `G` through a
finite quotient, the parameters are semisimple exactly when the order of `σ` is nonzero in `k`.

This file does not use representations. The isomorphism of the spherical Hecke algebra with the
twisted invariants is not proved here.

## Main definitions

* `TauCeti.Langlands.sphericalParameter`: the parameter of a character of the twisted invariants, a
  twisted conjugacy class.
* `TauCeti.Langlands.sphericalParameterEquiv`: the bijection from the characters to the twisted
  conjugacy classes that meet `T(k)`.
* `TauCeti.Langlands.LGroup.sphericalParameter`: the parameter as a conjugacy class in the L-group.

## Main results

* `TauCeti.Langlands.sphericalParameter_evalAffineOrbit`: the parameter of an evaluation.
* `TauCeti.Langlands.range_sphericalParameter`, `TauCeti.Langlands.sphericalParameter_injective`:
  the set of parameters, and that a parameter determines the character.
* `TauCeti.Langlands.LGroup.isSemisimple_sphericalParameter_iff`: when the parameters are
  semisimple.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §§7.3–7.5.
* A. Borel, *Automorphic L-functions*, §§6–7.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.Cocharacter TauCeti.CommHopfAlgCat
  TauCeti.DiagonalizableGroup WithConv
open BialgHom
open MonoidHom (TwistedConjClasses)

namespace TauCeti.Langlands

universe u

variable {k : Type u} [Field k] {X : Type*} [CommGroup X] {f : X →* X}

section Twisted

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {σ : H →ₐc[k] H}
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  [Finite (weylGroupOfFixedPoints σ π)]
  {c : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
  {a : fixedSubgroup f →* kˣ}
  (hc : c = a • (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)))

/-- **The spherical parameter** of a character `θ` of the invariants in `k[X ^ f]` for the action
twisted by `c = a • 1`: the `σ`-conjugacy class in `G(k)` of the orbit that corresponds to `θ` by
translation by `a⁻¹`. If `θ` is a character of the spherical Hecke algebra of an unramified group,
seen through the unnormalized Satake transform, `a` is a pseudoroot, `G` is the dual group and `σ`
is the action of a Frobenius element, then this is the Satake parameter. -/
noncomputable def sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (σ.mapDomain (A := k)).TwistedConjClasses :=
  twistedConjClassOfOrbit hπ hσ (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc θ)

/-- The parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of
the point `χ` of `D(X)`. -/
@[simp]
theorem sphericalParameter_evalAffineOrbit (χ : X →* kˣ) :
    sphericalParameter hπ hσ hc
        (c.evalAffineOrbit (Quotient.mk'' (a * χ.comp (fixedSubgroup f).subtype))) =
      .mk _ (π.mapDomain (pointsMulEquiv.symm χ)) := by
  rw [sphericalParameter, CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul_evalAffineOrbit]
  exact (congrArg (fun θ ↦ twistedConjClassOfOrbit hπ hσ (Quotient.mk'' θ))
    (inv_mul_cancel_left a _)).trans (twistedConjClassOfOrbit_mk hπ hσ χ)

/-- The parameters are the twisted conjugacy classes that contain a point of `D(X)`. -/
theorem range_sphericalParameter : Set.range (sphericalParameter hπ hσ hc) =
    Set.range fun t ↦ .mk (σ.mapDomain (A := k)) (π.mapDomain t) := by
  rw [← range_twistedConjClassOfOrbit hπ hσ]
  exact (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc).surjective.range_comp _

section Injective

variable [Algebra.FiniteType k H] {ψ : X →* Multiplicative ℤ} (hψf : ψ.comp f = ψ)
  (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
  (hW : ∀ w ∈ weylGroup π hπ, (w : X →* X).comp f = f.comp (w : X →* X) →
    w ∈ weylGroupOfFixedPoints σ π)

include hψf hψ hW

/-- **A character is determined by its parameter**, if `T = D(X)` is the centralizer of its
cocharacter `ψ`, `f` fixes `ψ`, and every element of the Weyl group that commutes with `f` has a
representative fixed by `σ`. -/
theorem sphericalParameter_injective : Function.Injective (sphericalParameter hπ hσ hc) :=
  (twistedConjClassOfOrbit_injective hπ hσ hψf hψ hW).comp
    (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc).injective

/-- **The classification by parameters.** Under the hypotheses of
`TauCeti.Langlands.sphericalParameter_injective`, the characters of the twisted invariants
correspond to the twisted conjugacy classes that contain a point of `D(X)`. -/
noncomputable def sphericalParameterEquiv : (c.monoidAlgebraInvariants →ₐ[k] k) ≃
    Set.range fun t ↦ TwistedConjClasses.mk (σ.mapDomain (A := k)) (π.mapDomain t) :=
  (Equiv.ofInjective _ (sphericalParameter_injective hπ hσ hc hψf hψ hW)).trans
    (.subtypeEquivRight (Set.ext_iff.mp (range_sphericalParameter hπ hσ hc)))

@[simp]
theorem coe_sphericalParameterEquiv_apply (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (sphericalParameterEquiv hπ hσ hc hψf hψ hW θ : (σ.mapDomain (A := k)).TwistedConjClasses) =
      sphericalParameter hπ hσ hc θ :=
  (rfl)

end Injective

end Twisted

namespace LGroup

variable {W : Type*} [Group W] {H : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H} {w : W}
  {π : H →ₐc[k] MonoidAlgebra k X}

/-- **Semisimple elements from points of a stable diagonalizable group.** Let `w` act on `D(X)`
through the endomorphism `f` of `X`. If `t` is a point of `D(X)`, then the element `(t, w)` of the
L-group is semisimple exactly when the order of the automorphism by which `w` acts on `G` is nonzero
in `K`. -/
theorem isSemisimple_mk_mapDomain_iff [Finite σ.range]
    (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
    {K : Type u} [Field K] [Algebra k K] {t : WithConv (MonoidAlgebra k X →ₐ[k] K)} :
    IsSemisimple (⟨π.mapDomain t, w⟩ : LGroup σ K) ↔ (orderOf (σ w) : K) ≠ 0 := by
  refine ⟨fun h ↦ h.natCast_orderOf_apply_right_ne_zero, fun hw ↦ ?_⟩
  -- The criterion by twisted norms needs a perfect field, so pass to an algebraic closure.
  let L := AlgebraicClosure K
  let φ : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have h (s : WithConv (MonoidAlgebra k X →ₐ[k] L)) :
      π.mapDomain (pointsMap f s) = pointsAction σ L w (π.mapDomain s) := by
    rw [pointsAction_apply, pointsMap, ← MonoidHom.comp_apply, ← mapDomain_comp, ← hσ,
      mapDomain_comp, MonoidHom.comp_apply]
  have hx : LGroup.mapValue σ φ ⟨π.mapDomain t, w⟩ = ⟨π.mapDomain (AlgHom.mapValue φ t), w⟩ :=
    SemidirectProduct.ext (by rw [mapValue_left, mapDomain_mapValue_apply]) (by simp)
  have hL : (orderOf (σ w) : L) ≠ 0 := by simpa using (algebraMap K L).injective.ne hw
  refine .of_mapValue φ (hx ▸ ?_)
  refine (isSemisimple_iff_twistedNorm (x := ⟨_, w⟩) hL (pow_orderOf_eq_one _)).mpr ?_
  -- The twisted norm of a point of `D(X)` is again a point of `D(X)`.
  exact MonoidHom.map_twistedNorm (τ' := (pointsAction σ L w).toMonoidHom) π.mapDomain h _ _ ▸
    (isSemisimplePoint _).mapDomain π

variable [IsAlgClosed k] (hπ : Function.Surjective π)
  (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  [Finite (weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π)]
  {c : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
  {a : fixedSubgroup f →* kˣ}
  (hc : c = a • (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)))

/-- **The spherical parameter as a conjugacy class in the L-group** `G(k) ⋊ W`, over the element
`w` of `W`. It is the image of `TauCeti.Langlands.sphericalParameter` under the correspondence
between twisted conjugacy classes in `G(k)` and conjugacy classes over `w`. -/
noncomputable def sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) : ConjClass σ k :=
  InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w <|
    TwistedConjClasses.congr (.refl _) (MonoidHom.ext fun x ↦ (pointsAction_apply σ w x).symm)
      (Langlands.sphericalParameter hπ hσ hc θ)

/-- The parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of
`(χ, w)`. -/
@[simp]
theorem sphericalParameter_evalAffineOrbit (χ : X →* kˣ) :
    sphericalParameter hπ hσ hc
        (c.evalAffineOrbit (Quotient.mk'' (a * χ.comp (fixedSubgroup f).subtype))) =
      .mk ⟨π.mapDomain (pointsMulEquiv.symm χ), w⟩ := by
  simp [sphericalParameter]

/-- The parameters are the classes of the elements `(t, w)`, where `t` is a point of `D(X)`. -/
theorem range_sphericalParameter : Set.range (sphericalParameter hπ hσ hc) =
    Set.range fun t ↦ .mk ⟨π.mapDomain t, w⟩ := by
  -- `sphericalParameter` is by definition a composition with the parameter as a twisted class.
  refine (Set.range_comp (fun c ↦ (InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w
    (TwistedConjClasses.congr (.refl _) _ c) : ConjClass σ k)) _).trans ?_
  rw [Langlands.range_sphericalParameter, ← Set.range_comp]
  exact congrArg Set.range (funext fun t ↦ by simp)

/-- A character is determined by its parameter in the L-group, under the hypotheses of
`TauCeti.Langlands.sphericalParameter_injective`. -/
theorem sphericalParameter_injective [Algebra.FiniteType k H] {ψ : X →* Multiplicative ℤ}
    (hψf : ψ.comp f = ψ) (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ v ∈ weylGroup π hπ, (v : X →* X).comp f = f.comp (v : X →* X) →
      v ∈ weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π) :
    Function.Injective (sphericalParameter hπ hσ hc) :=
  Subtype.val_injective.comp <| (Equiv.injective _).comp <| (Equiv.injective _).comp <|
    Langlands.sphericalParameter_injective hπ hσ hc hψf hψ hW

@[simp]
theorem right_sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (sphericalParameter hπ hσ hc θ).right = w :=
  (InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w _).property

/-- **Spherical parameters are semisimple** exactly when the order of the automorphism by which `w`
acts on `G` is nonzero in `k`, for example in characteristic zero. -/
theorem isSemisimple_sphericalParameter_iff [Finite σ.range]
    {θ : c.monoidAlgebraInvariants →ₐ[k] k} :
    (sphericalParameter hπ hσ hc θ).IsSemisimple ↔ (orderOf (σ w) : k) ≠ 0 := by
  obtain ⟨t, ht⟩ := (range_sphericalParameter hπ hσ hc).le ⟨θ, rfl⟩
  rw [← ht]
  exact ConjClass.isSemisimple_mk.trans (isSemisimple_mk_mapDomain_iff hσ)

end LGroup

end TauCeti.Langlands
