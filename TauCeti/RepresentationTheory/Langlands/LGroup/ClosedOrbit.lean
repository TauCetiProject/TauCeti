/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
public import TauCeti.RepresentationTheory.Langlands.SphericalParameter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Integral

/-!
# Semisimple classes over a Frobenius element

Let a group `W` act on an affine group `G = Spec H` of finite type over an algebraically closed
field `k` through a homomorphism `σ` with finite image, and fix an element `w` of `W`. In the
application `G` is the dual group of an unramified reductive group over a local field and `w` is a
Frobenius element. Conjugation by `G(k)` on the elements `(g, w)` of the L-group `G(k) ⋊ W` is
twisted conjugation `g ↦ x g w(x)⁻¹` on `G(k)`.

We show that the orbit of a semisimple element `(g, w)` is closed. Now let `T = D(X)` be a closed
diagonalizable subgroup of `G`, stable under `w`, and suppose that `G` is geometrically reductive
and that twisted class functions are determined by their restriction to `T`
(`BialgHom.twistedClassFunctionsRestrictFixed_injective_of_cocharacter` is a criterion for this).
Then every semisimple element `(g, w)` is conjugate to an element `(t, w)` with `t` in `T(k)`. If
the order of the action of `w` is nonzero in `k`, then the following are equivalent:

* `(g, w)` is semisimple;
* the orbit of `(g, w)` is closed;
* the orbit of `(g, w)` meets `T(k) × {w}`.

Consequently the spherical parameters of `TauCeti.Langlands.LGroup.sphericalParameter` are exactly
the semisimple classes over `w`.

For the proof let `V` be a faithful representation of the finite form `G ⋊ σ(W)` and let `F` be the
action of `w` on it. Then `F g = w(g) F` and `F` has finite order, so the results on
twisted class functions apply to `V` and `F`. By integrality over the algebra of twisted class
functions there is a point `t` of `T` at which all twisted class functions take the same value as
at `g`. The orbits of `(t, w)` and `(g, w)` are both closed, so they are equal.

## Main results

* `TauCeti.Langlands.LGroup.IsSemisimple.hasClosedOrbit`: the orbit of a semisimple element is
  closed.
* `TauCeti.Langlands.LGroup.isIntegral_twistedClassFunctionsRestrictFixed`: integrality of the
  restriction to `T` for the action of an element of `W`.
* `TauCeti.Langlands.LGroup.IsSemisimple.exists_mk_eq`: semisimple elements over `w` are conjugate
  into `T`.
* `TauCeti.Langlands.LGroup.isSemisimple_iff_exists_mk_eq`,
  `TauCeti.Langlands.LGroup.hasClosedOrbit_iff_isSemisimple`: the equivalences above.
* `TauCeti.Langlands.LGroup.range_sphericalParameter_eq_setOf_isSemisimple`: the spherical
  parameters are the semisimple classes over `w`.

## References

* A. Borel, *Automorphic L-functions*, §§6–8.
* R. Kottwitz, D. Shelstad, *Foundations of twisted endoscopy*, §1.1, for the conjugacy of
  semisimple elements into a maximal torus.
* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open CategoryTheory SemidirectProduct TauCeti TauCeti.CommHopfAlgCat TauCeti.Comodule
  TauCeti.ComoduleAlgebra TauCeti.DiagonalizableGroup TauCeti.HopfAlgebra WithConv
open BialgHom (twistedClassFunctions twistedClassFunctionsRestrictFixed
  twoSidedTranslationComoduleAlgebra)
open scoped TensorProduct

namespace TauCeti.Langlands.LGroup

universe u

section FiniteForm

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]

/-- A faithful representation `V` of the finite form `G ⋊ Q`, restricted to `G`, together with the
action `F` of an element `q` of `Q`: we have `F g = q(g) F` for all points `g` of `G`, the order of
`F` divides that of `q`, and `g F` is semisimple if `(g, q)` is. -/
private theorem exists_faithful_intertwiner {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H)
    (q : Q) : ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V)
      (F : Module.End k V), IsFaithful (k := k) (H := H) (V := V) ∧
        F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
          corestrictCoact (M := V) ((ρ q)⁻¹).asIso.hom.hom.toCoalgHom ∘ₗ F ∧
        F ^ orderOf q = 1 ∧
        ∀ g : WithConv (H →ₐ[k] k), IsSemisimplePoint (ConstantGroup.semidirectPoint ρ k ⟨g, q⟩) →
          Module.End.IsSemisimple (basePointsRepresentation V g * F) := by
  obtain ⟨M, hM⟩ := exists_isFaithful (k := k) (H := (ConstantGroup.action ρ).coordinateHopfAlgebra)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let i := (ConstantGroup.action ρ).coordinateInl.hom
  let c : Comodule k H M := Corestrict i.toCoalgHom
  let s := ConstantGroup.semidirectPoint ρ k
  have hi {A : Type u} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) :
      endOfPoint (H := H) M g.ofConv =
        endOfPoint (H := (ConstantGroup.action ρ).coordinateHopfAlgebra) M
          (i.mapDomain g).ofConv := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv]
    exact endOfPoint_corestrict i g.ofConv
  refine ⟨M, inferInstance, inferInstance, c, basePointsRepresentation M (s (inr q)),
    isFaithful_corestrict_of_surjective i (ConstantGroup.action ρ).coordinateInl_surjective hM,
    ?_, ?_, fun g hg ↦ ?_⟩
  · -- On points this is the relation `(1, q) (p, 1) = (q(p), 1) (1, q)` in `G ⋊ Q`.
    refine (PointRepresentation.map_coact_iff_baseChange_comp_endOfPoint c
      (Corestrict ((ρ q)⁻¹).asIso.hom.hom.toCoalgHom) _).mpr fun A p ↦ ?_
    have h : endOfPoint (H := H) M (p.ofConv.comp (((ρ q)⁻¹).asIso.hom.hom : H →ₐ[k] H)) =
        endOfPoint (H := H) M (pointsAction ρ A q p).ofConv := by
      rw [pointsAction_apply, BialgHom.mapDomain_apply, ofConv_toConv]
    rw [endOfPoint_corestrict ((ρ q)⁻¹).asIso.hom.hom p.ofConv, h, hi, hi,
      ← endOfPoint_mapValue_algebraOfId, ← endOfPoint_convMul, ← endOfPoint_convMul,
      ConstantGroup.mapValue_semidirectPoint_inr, ← ConstantGroup.semidirectPoint_inl,
      ← ConstantGroup.semidirectPoint_inl, ← map_mul, ← map_mul]
    congr 2
    exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))
  · rw [← map_pow, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one, map_one]
  · have h : basePointsRepresentation (H := H) M g = basePointsRepresentation M (s (inl g)) := by
      rw [basePointsRepresentation_eq_conj_endOfPoint, basePointsRepresentation_eq_conj_endOfPoint,
        hi, ConstantGroup.semidirectPoint_inl]
    rw [h, ← map_mul, ← map_mul, ← mk_eq_inl_mul_inr]
    exact (isSemisimple_endOfPoint_iff_basePointsRepresentation _).mp (hg.isSemisimple_endOfPoint M)

end FiniteForm

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {W : Type*} [Group W] {σ : W →* Aut H} [Finite σ.range]

/-- **Semisimple elements of the L-group have closed orbits.** Let `G` be geometrically reduced and
of finite type over an algebraically closed field `k`. If the element `(g, w)` of the L-group is
semisimple, then the orbit of `g` under twisted conjugation `g ↦ x g w(x)⁻¹` by `G` is closed. -/
theorem IsSemisimple.hasClosedOrbit [IsAlgClosed k] [Algebra.IsGeometricallyReduced k H]
    {x : LGroup σ k} (hx : IsSemisimple x) :
    letI := twoSidedTranslationComoduleAlgebra (.id k H) ((σ x.right)⁻¹).asIso.hom.hom
    HasClosedOrbit H x.left.ofConv := by
  obtain ⟨V, _, _, _, F, hV, hF, hFn, hs⟩ :=
    exists_faithful_intertwiner σ.range.subtype (σ.rangeRestrict x.right)
  refine hV.hasClosedOrbit_of_isSemisimple hF ?_ (hs _ ?_)
  · exact (isUnit_pow_iff (orderOf_pos _).ne').mp (hFn ▸ isUnit_one)
  · rw [isSemisimple_def, toFiniteForm_apply] at hx
    exact hx

variable {X : Type*} [CommGroup X] {f : X →* X} {π : H →ₐc[k] MonoidAlgebra k X} {w : W}

/-- **Integrality over the twisted class functions.** Let the element `w` of `W` act on the closed
diagonalizable subgroup `T = D(X)` of `G` through the endomorphism `f` of `X`. Then `k[X ^ f]` is
integral over the restrictions to `T` of the twisted class functions of `G` for `w`. -/
theorem isIntegral_twistedClassFunctionsRestrictFixed (hπ : Function.Surjective π)
    (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π) :
    (twistedClassFunctionsRestrictFixed π hσ).toRingHom.IsIntegral := by
  obtain ⟨V, _, _, _, F, hV, hF, hFn, -⟩ :=
    exists_faithful_intertwiner σ.range.subtype (σ.rangeRestrict w)
  have := hV.finite
  exact BialgHom.isIntegral_twistedClassFunctionsRestrictFixed π hF (orderOf_pos _).ne' hFn hσ
    (hV.closure_setOf_weightSpace_ne_bot_eq_top hπ)

variable [IsAlgClosed k] [Algebra.IsGeometricallyReduced k H]
  (hH : Bialgebra.IsGeometricallyReductive k H) (hπ : Function.Surjective π)
  (hσ : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  (hinj : Function.Injective (twistedClassFunctionsRestrictFixed π hσ))

include hH hπ hσ hinj

/-- **Closed orbits over `w` meet the torus.** If the orbit of `g` under twisted conjugation
`g ↦ x g w(x)⁻¹` is closed, then `(g, w)` is conjugate under `G(k)` to `(t, w)` for some point `t`
of `T`. Here the order of the automorphism by which `w` acts on `G` must be nonzero in `k`. -/
theorem exists_mk_eq_of_hasClosedOrbit (hw : (orderOf (σ w) : k) ≠ 0) {g : WithConv (H →ₐ[k] k)}
    (hg : letI := twoSidedTranslationComoduleAlgebra (.id k H) ((σ w)⁻¹).asIso.hom.hom
      HasClosedOrbit H g.ofConv) :
    ∃ t, (.mk ⟨π.mapDomain t, w⟩ : ConjClass σ k) = .mk ⟨g, w⟩ := by
  -- There is a point `t` of `T` at which all twisted class functions have the same value as at `g`.
  obtain ⟨t, ht⟩ := BialgHom.exists_mapDomain_comp_val_eq
    (isIntegral_twistedClassFunctionsRestrictFixed hπ hσ) hinj
    (g.ofConv.comp (twistedClassFunctions ((σ w)⁻¹).asIso.hom.hom).val)
  refine ⟨t, ConjClass.mk_eq_mk_iff_twistedConjClasses.mpr ?_⟩
  refine (BialgHom.twistedConjClasses_mk_eq_mk_iff_of_hasClosedOrbit hH ?_ hg).mpr fun p hp ↦
    DFunLike.congr_fun ht ⟨p, hp⟩
  exact ((isSemisimple_mk_mapDomain_iff hσ (t := t)).mpr hw).hasClosedOrbit

/-- **Semisimple elements over `w` are conjugate into the torus.** If `(g, w)` is semisimple, then
it is conjugate under `G(k)` to `(t, w)` for some point `t` of `T`. -/
theorem IsSemisimple.exists_mk_eq {g : WithConv (H →ₐ[k] k)}
    (hg : IsSemisimple (⟨g, w⟩ : LGroup σ k)) :
    ∃ t, (.mk ⟨π.mapDomain t, w⟩ : ConjClass σ k) = .mk ⟨g, w⟩ :=
  exists_mk_eq_of_hasClosedOrbit hH hπ hσ hinj hg.natCast_orderOf_apply_right_ne_zero
    hg.hasClosedOrbit

/-- **The semisimple elements over `w` are the conjugates of points of the torus.** Let `G` be
geometrically reductive, geometrically reduced and of finite type over an algebraically closed field
`k`, and let `T = D(X)` be a closed diagonalizable subgroup on which `w` acts through `f`, such that
twisted class functions are determined by their restriction to `T`. If the order of the automorphism
by which `w` acts on `G` is nonzero in `k`, then `(g, w)` is semisimple exactly when it is conjugate
under `G(k)` to `(t, w)` for some point `t` of `T`. -/
theorem isSemisimple_iff_exists_mk_eq (hw : (orderOf (σ w) : k) ≠ 0) {g : WithConv (H →ₐ[k] k)} :
    IsSemisimple (⟨g, w⟩ : LGroup σ k) ↔
      ∃ t, (.mk ⟨π.mapDomain t, w⟩ : ConjClass σ k) = .mk ⟨g, w⟩ := by
  refine ⟨fun hx ↦ hx.exists_mk_eq hH hπ hσ hinj, ?_⟩
  rintro ⟨t, ht⟩
  rw [← ConjClass.isSemisimple_mk, ← ht, ConjClass.isSemisimple_mk,
    isSemisimple_mk_mapDomain_iff hσ]
  exact hw

/-- **The closed orbits over `w` are the semisimple ones.** Under the hypotheses of
`TauCeti.Langlands.LGroup.isSemisimple_iff_exists_mk_eq`, the orbit of `g` under twisted conjugation
`g ↦ x g w(x)⁻¹` by `G` is closed exactly when `(g, w)` is semisimple. -/
theorem hasClosedOrbit_iff_isSemisimple (hw : (orderOf (σ w) : k) ≠ 0)
    {g : WithConv (H →ₐ[k] k)} :
    (letI := twoSidedTranslationComoduleAlgebra (.id k H) ((σ w)⁻¹).asIso.hom.hom;
      HasClosedOrbit H g.ofConv) ↔ IsSemisimple (⟨g, w⟩ : LGroup σ k) :=
  ⟨fun h ↦ (isSemisimple_iff_exists_mk_eq hH hπ hσ hinj hw).mpr
    (exists_mk_eq_of_hasClosedOrbit hH hπ hσ hinj hw h), fun h ↦ h.hasClosedOrbit⟩

/-- **The spherical parameters are the semisimple classes over `w`**, under the hypotheses of
`TauCeti.Langlands.LGroup.isSemisimple_iff_exists_mk_eq`. -/
theorem range_sphericalParameter_eq_setOf_isSemisimple (hw : (orderOf (σ w) : k) ≠ 0)
    [Finite (BialgHom.weylGroupOfFixedPoints ((σ w)⁻¹).asIso.hom.hom π)]
    {c : CrossedCocycle ((BialgHom.weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ)}
    {a : fixedSubgroup f →* kˣ}
    (hc : c = a • (1 : CrossedCocycle ((BialgHom.weylGroupOfFixedPointsHom hπ hσ).dualAction kˣ))) :
    Set.range (sphericalParameter hπ hσ hc) =
      {C : ConjClass σ k | C.right = w ∧ C.IsSemisimple} := by
  rw [range_sphericalParameter]
  ext C
  induction C using InlConjClasses.ind with | h x =>
  rw [Set.mem_range, Set.mem_ofPred_eq, InlConjClasses.right_mk, ConjClass.isSemisimple_mk]
  constructor
  · rintro ⟨t, ht⟩
    obtain rfl : w = x.right := by simpa using congrArg InlConjClasses.right ht
    exact ⟨rfl, (isSemisimple_iff_exists_mk_eq hH hπ hσ hinj hw).mpr ⟨t, ht⟩⟩
  · rintro ⟨rfl, hx⟩
    exact (isSemisimple_iff_exists_mk_eq hH hπ hσ hinj hw).mp hx

end TauCeti.Langlands.LGroup
