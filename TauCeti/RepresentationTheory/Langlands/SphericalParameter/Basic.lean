/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.TwistedConjClasses
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass

/-!
# Parameters of characters of twisted invariants

Let `G = Spec H` be an affine group over an algebraically closed field `k`, for example the dual
group of an unramified reductive group over a nonarchimedean local field, and let `σ` be an
endomorphism of `G`, for example the action of a Frobenius element. Let `T = D(X)` be a
diagonalizable closed subgroup on which `σ` acts through the endomorphism `f` of `X`. The group `W`
of `BialgHom.weylGroupOfFixedPoints` acts on the group `X ^ f` of characters fixed by `f`. We assume
that `W` is finite. If `G` is of finite type, then this holds by
`BialgHom.finite_weylGroupOfFixedPoints`.

For a cocycle `c` consider the invariants of `W` in `k[X ^ f]` for the action twisted by `c`. A
character `a` of `X ^ f` with `c = a • 1`, such as a pseudoroot
(`TauCeti.IsPseudoroot.eq_smul_one`), turns a character of this algebra of invariants into a
`W`-orbit of characters of `X ^ f`. This file defines the parameter of the character: the
`σ`-conjugacy class in `G(k)` that this orbit gives by `BialgHom.twistedConjClassOfOrbit`. The
parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of the point
`χ` of `T`.

The intended application is to the unnormalized Satake transform of an unramified group over a local
field of residue characteristic `p`, for coefficients `k` of characteristic different from `p`. Its
values are invariants of this kind, for a cocycle whose values are powers of the order `q` of the
residue field, which is a unit in `k`. The construction of the parameter is purely algebraic and has
no hypothesis on the characteristic.

The parameters are the `σ`-conjugacy classes that meet `T(k)`. If `G` is of finite type, `T` is the
centralizer of a cocharacter fixed by `f`, and every element of the Weyl group that commutes with
`f` has a representative fixed by `σ`, then a character is determined by its parameter. The last two
conditions hold in characteristic zero if `G` is split reductive with a pinning, `T` is the maximal
torus of this pinning, and `σ` is the automorphism by which an element acts in an action on `G` that
preserves the pinning and lifts an action on the based root datum of a root model; see
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.sphericalParameter_injective`. For the trivial
cocycle and `a = 1` the algebra is `BialgHom.weylInvariantsOfFixedPoints`, by
`BialgHom.weylInvariantsOfFixedPoints_eq_monoidAlgebraInvariants`.

If `σ` is the action of an element `w` of a group acting on `G`, then the `σ`-conjugacy classes in
`G(k)` correspond to the classes of elements `(g, w)` of the L-group under conjugation by the normal
factor `G(k)`. Conjugation by the whole L-group can identify more elements. If the group acts on `G`
through a finite quotient, then the parameters, as classes in the L-group, are semisimple exactly
when the order of `σ` is nonzero in `k`.

This file does not use representations. The isomorphism of the spherical Hecke algebra with the
twisted invariants is not proved here.

## Main definitions

* `TauCeti.Langlands.sphericalParameter`: the parameter of a character of the twisted invariants, a
  twisted conjugacy class.
* `TauCeti.Langlands.sphericalParameterEquiv`: the bijection from the characters to the twisted
  conjugacy classes that meet `T(k)`.
* `TauCeti.Langlands.LGroup.sphericalParameter`: the parameter as a class in the L-group, for
  conjugation by `G(k)`.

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

variable [IsAlgClosed k] {H : Type*} [Semiring H] [HopfAlgebra k H]
  {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {σ : H →ₐc[k] H}
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  [Finite (weylGroupOfFixedPoints σ π)]
  {c : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
  {a : fixedSubgroup f →* kˣ}
  (hc : c = a • (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)))

/-- **The spherical parameter** of a character `θ` of the invariants in `k[X ^ f]` for the action
twisted by `c = a • 1`: the `σ`-conjugacy class in `G(k)` of the orbit that corresponds to `θ` by
translation by `a⁻¹`. The construction is intended to give the Satake parameter of a character of
the spherical Hecke algebra of an unramified group, for `k` of characteristic different from the
residue characteristic. The identification of that algebra with the twisted invariants is not proved
here. -/
noncomputable def sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (σ.mapDomain (A := k)).TwistedConjClasses :=
  twistedConjClassOfOrbit hπ hσ (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc θ)

/-- The parameter of `θ` is the `σ`-conjugacy class of the orbit of characters of `X ^ f` that
corresponds to `θ`. -/
theorem sphericalParameter_def (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    sphericalParameter hπ hσ hc θ =
      twistedConjClassOfOrbit hπ hσ (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc θ) :=
  (rfl)

/-- The parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of
the point `χ` of `D(X)`. -/
@[simp]
theorem sphericalParameter_evalAffineOrbit (χ : X →* kˣ) :
    sphericalParameter hπ hσ hc
        (c.evalAffineOrbit (Quotient.mk'' (a * χ.comp (fixedSubgroup f).subtype))) =
      .mk _ (π.mapDomain (pointsMulEquiv.symm χ)) := by
  rw [sphericalParameter_def, CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul_evalAffineOrbit]
  exact (congrArg (fun θ ↦ twistedConjClassOfOrbit hπ hσ (Quotient.mk'' θ))
    (inv_mul_cancel_left a _)).trans (twistedConjClassOfOrbit_mk hπ hσ χ)

/-- The parameters are the twisted conjugacy classes that contain a point of `D(X)`. -/
theorem range_sphericalParameter : Set.range (sphericalParameter hπ hσ hc) =
    Set.range fun t ↦ .mk (σ.mapDomain (A := k)) (π.mapDomain t) := by
  rw [← range_twistedConjClassOfOrbit hπ hσ, funext (sphericalParameter_def hπ hσ hc)]
  exact (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc).surjective.range_comp _

end Twisted

section Injective

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {σ : H →ₐc[k] H}
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  {c : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
  {a : fixedSubgroup f →* kˣ}
  (hc : c = a • (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)))
  {ψ : X →* Multiplicative ℤ} (hψf : ψ.comp f = ψ)
  (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
  (hW : ∀ w ∈ weylGroup π hπ, (w : X →* X).comp f = f.comp (w : X →* X) →
    w ∈ weylGroupOfFixedPoints σ π)

include hψf hψ hW

/-- **A character is determined by its parameter**, if `T = D(X)` is the centralizer of its
cocharacter `ψ`, `f` fixes `ψ`, and every element of the Weyl group that commutes with `f` has a
representative fixed by `σ`. The Weyl group of the fixed points of `σ` is finite here, because `G`
is of finite type. -/
theorem sphericalParameter_injective :
    letI := finite_weylGroupOfFixedPoints σ hπ
    Function.Injective (sphericalParameter hπ hσ hc) := by
  have := finite_weylGroupOfFixedPoints σ hπ
  rw [funext (sphericalParameter_def hπ hσ hc)]
  exact (twistedConjClassOfOrbit_injective hπ hσ hψf hψ hW).comp
    (CrossedCocycle.algHomEquivAffineOrbitsOfEqSMul hc).injective

/-- **The classification by parameters.** Under the hypotheses of
`TauCeti.Langlands.sphericalParameter_injective`, the characters of the twisted invariants
correspond to the twisted conjugacy classes that contain a point of `D(X)`. -/
noncomputable def sphericalParameterEquiv : (c.monoidAlgebraInvariants →ₐ[k] k) ≃
    Set.range fun t ↦ TwistedConjClasses.mk (σ.mapDomain (A := k)) (π.mapDomain t) :=
  letI := finite_weylGroupOfFixedPoints σ hπ
  (Equiv.ofInjective _ (sphericalParameter_injective hπ hσ hc hψf hψ hW)).trans
    (.subtypeEquivRight (Set.ext_iff.mp (range_sphericalParameter hπ hσ hc)))

@[simp]
theorem coe_sphericalParameterEquiv_apply (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (sphericalParameterEquiv hπ hσ hc hψf hψ hW θ : (σ.mapDomain (A := k)).TwistedConjClasses) =
      letI := finite_weylGroupOfFixedPoints σ hπ
      sphericalParameter hπ hσ hc θ :=
  (rfl)

/-- The character whose parameter is the class of the point `χ` of `D(X)` is the evaluation at the
point `a * χ` of the twisted invariants. The image of the point `χ` in `G` is written here in the
form to which `simp` rewrites `π.mapDomain (pointsMulEquiv.symm χ)`. -/
@[simp]
theorem sphericalParameterEquiv_symm_mk_point (χ : X →* kˣ)
    (h : TwistedConjClasses.mk (σ.mapDomain (A := k)) (toConv ((point χ).comp π.toAlgHom)) ∈
      Set.range fun t ↦ TwistedConjClasses.mk (σ.mapDomain (A := k)) (π.mapDomain t)) :
    (sphericalParameterEquiv hπ hσ hc hψf hψ hW).symm ⟨_, h⟩ =
      c.evalAffineOrbit (Quotient.mk'' (a * χ.comp (fixedSubgroup f).subtype)) :=
  (Equiv.symm_apply_eq _).mpr <| Subtype.ext <| by simp

end Injective

namespace LGroup

variable {W : Type*} [Group W] {H : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H} {w : W}
  {π : H →ₐc[k] MonoidAlgebra k X} [IsAlgClosed k] (hπ : Function.Surjective π)
  (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  [Finite (weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π)]
  {c : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
  {a : fixedSubgroup f →* kˣ}
  (hc : c = a • (1 : CrossedCocycle ((weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)))

/-- **The spherical parameter as a class in the L-group** `G(k) ⋊ W`, over the element `w` of `W`.
Classes are taken for conjugation by the normal factor `G(k)`, not by the whole semidirect product,
which can identify different parameters. This is the image of `TauCeti.Langlands.sphericalParameter`
under the correspondence between twisted conjugacy classes in `G(k)` and `G(k)`-conjugacy classes of
elements over `w`. -/
noncomputable def sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) : ConjClass σ k :=
  InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w <|
    TwistedConjClasses.congr (.refl _) (MonoidHom.ext fun x ↦ (pointsAction_apply σ w x).symm)
      (Langlands.sphericalParameter hπ hσ hc θ)

/-- The parameter in the L-group is the class over `w` that corresponds to the twisted conjugacy
class `TauCeti.Langlands.sphericalParameter`. -/
theorem sphericalParameter_def (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    sphericalParameter hπ hσ hc θ = InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w
      (TwistedConjClasses.congr (.refl _) (MonoidHom.ext fun x ↦ (pointsAction_apply σ w x).symm)
        (Langlands.sphericalParameter hπ hσ hc θ)) :=
  (rfl)

/-- The parameter of the evaluation at the point `a * χ` of the twisted invariants is the class of
`(χ, w)`. -/
@[simp]
theorem sphericalParameter_evalAffineOrbit (χ : X →* kˣ) :
    sphericalParameter hπ hσ hc
        (c.evalAffineOrbit (Quotient.mk'' (a * χ.comp (fixedSubgroup f).subtype))) =
      .mk ⟨π.mapDomain (pointsMulEquiv.symm χ), w⟩ := by
  simp [sphericalParameter_def]

/-- The parameters are the classes of the elements `(t, w)`, where `t` is a point of `D(X)`. -/
theorem range_sphericalParameter : Set.range (sphericalParameter hπ hσ hc) =
    Set.range fun t ↦ .mk ⟨π.mapDomain t, w⟩ := by
  rw [funext (sphericalParameter_def hπ hσ hc)]
  refine (Set.range_comp (fun c ↦ (InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w
    (TwistedConjClasses.congr (.refl _) _ c) : ConjClass σ k)) _).trans ?_
  rw [Langlands.range_sphericalParameter, ← Set.range_comp]
  exact congrArg Set.range (funext fun t ↦ by simp)

omit [Finite (weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π)] in
/-- A character is determined by its parameter, a `G(k)`-conjugacy class in the L-group, under the
hypotheses of `TauCeti.Langlands.sphericalParameter_injective`. -/
theorem sphericalParameter_injective [Algebra.FiniteType k H] {ψ : X →* Multiplicative ℤ}
    (hψf : ψ.comp f = ψ) (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ v ∈ weylGroup π hπ, (v : X →* X).comp f = f.comp (v : X →* X) →
      v ∈ weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π) :
    letI := finite_weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom hπ
    Function.Injective (sphericalParameter hπ hσ hc) := by
  have := finite_weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom hπ
  rw [funext (sphericalParameter_def hπ hσ hc)]
  exact Subtype.val_injective.comp <| (Equiv.injective _).comp <| (Equiv.injective _).comp <|
    Langlands.sphericalParameter_injective hπ hσ hc hψf hψ hW

@[simp]
theorem right_sphericalParameter (θ : c.monoidAlgebraInvariants →ₐ[k] k) :
    (sphericalParameter hπ hσ hc θ).right = w := by
  rw [sphericalParameter_def]
  exact (InlConjClasses.twistedConjClassesEquiv (pointsAction σ k) w _).property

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
