/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.ConjugacyDescent
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints

/-!
# Semisimple conjugacy classes of the L-group over an extension of algebraically closed fields

Let `k ⊆ K` be algebraically closed fields, for example the field of algebraic numbers in an
algebraic closure of `ℚ_[ℓ]`, and let a group `W` act on an affine group `G = Spec H` over `k`
through a homomorphism `σ : W →* Aut H` with finite range. This file compares the conjugacy classes
of the L-groups `G(k) ⋊ W` and `G(K) ⋊ W`.

The map on conjugacy classes is injective if `G` is of finite type. A semisimple element `x` of
`G(K) ⋊ W` is conjugate to an element of `G(k) ⋊ W` exactly when its eigenvalues on a faithful
finite-dimensional representation of the finite form `G ⋊ σ(W)` lie in `k`, and the conjugating
element can be taken in `G(K)`. For example, the class of an unramified Satake parameter with
`ℓ`-adic coefficients comes from a class over the algebraic numbers as soon as its eigenvalues on
one faithful representation are algebraic numbers.

## Main results

* `TauCeti.Langlands.LGroup.isConj_mapValue_ofId_iff`: for `G` of finite type, two elements over `k`
  are conjugate if they are conjugate over some nonzero `k`-algebra.
* `TauCeti.Langlands.LGroup.conjClasses_map_mapValue_ofId_injective`: so the map to the conjugacy
  classes over a nonzero `k`-algebra is injective.
* `TauCeti.Langlands.LGroup.IsSemisimple.exists_conj_mapValue_ofId`: a semisimple element whose
  eigenvalues on a faithful representation lie in `k` is conjugate under `G(K)` to a semisimple
  element over `k`.
* `TauCeti.Langlands.LGroup.IsSemisimple.exists_isConj_mapValue_ofId_iff`: the criterion.
* `TauCeti.Langlands.LGroup.IsSemisimple.existsUnique_conjClasses_map_eq`: the class over `k` is
  unique.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.
* A. Borel, *Automorphic L-functions*, §§2 and 6.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v}
  [Group W] {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K]

omit [Finite σ.range] in
/-- **Conjugacy in the L-group does not depend on the field.** Let `G` be of finite type over an
algebraically closed field `k`. Two elements of `G(k) ⋊ W` are conjugate over some nonzero
`k`-algebra exactly when they are conjugate over `k`. -/
theorem isConj_mapValue_ofId_iff [Algebra.FiniteType k H] (A : Type*) [CommRing A] [Nontrivial A]
    [Algebra k A] {y y' : LGroup σ k} :
    IsConj (mapValue σ (Algebra.ofId k A) y) (mapValue σ (Algebra.ofId k A) y') ↔ IsConj y y' := by
  refine ⟨fun h ↦ ?_, fun h ↦ MonoidHom.map_isConj _ h⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  -- The conjugating element has coefficients in a finitely generated subalgebra `R` of `A`.
  let R := c.left.ofConv.range
  have : Algebra.FiniteType k R := .of_surjective _ c.left.ofConv.rangeRestrict_surjective
  let d : LGroup σ R := ⟨toConv c.left.ofConv.rangeRestrict, c.right⟩
  have hd : mapValue σ R.val d = c := SemidirectProduct.ext (by simp [d, R]) (by simp [d])
  have hR (z : LGroup σ k) : mapValue σ R.val (mapValue σ (Algebra.ofId k R) z) =
      mapValue σ (Algebra.ofId k A) z := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, Algebra.comp_ofId]
  have hd' : d * mapValue σ (Algebra.ofId k R) y * d⁻¹ = mapValue σ (Algebra.ofId k R) y' :=
    mapValue_injective σ (f := R.val) Subtype.val_injective (by
      rw [map_mul, map_mul, map_inv, hd, hR, hR, hc])
  -- Specialize along a `k`-point `s` of `R`.
  obtain ⟨s⟩ := nonempty_algHom_of_isAlgClosed (k := k) (A := R)
  have hs (z : LGroup σ k) : mapValue σ s (mapValue σ (Algebra.ofId k R) z) = z := by
    rw [← MonoidHom.comp_apply, ← mapValue_comp, Algebra.comp_ofId, Algebra.ofId_self, mapValue_id,
      MonoidHom.id_apply]
  refine isConj_iff.mpr ⟨mapValue σ s d, ?_⟩
  simpa only [map_mul, map_inv, hs] using congrArg (mapValue σ s) hd'

omit [Finite σ.range] in
/-- **The conjugacy classes of the L-group over an algebraically closed field inject into those over
an extension.** Let `G` be of finite type over an algebraically closed field `k`, and let `A` be a
nonzero `k`-algebra. Then the map from the conjugacy classes of `G(k) ⋊ W` to those of `G(A) ⋊ W` is
injective. -/
theorem conjClasses_map_mapValue_ofId_injective [Algebra.FiniteType k H] (A : Type*) [CommRing A]
    [Nontrivial A] [Algebra k A] :
    Function.Injective (ConjClasses.map (mapValue σ (Algebra.ofId k A))) := by
  refine ConjClasses.forall_isConj.mpr fun y ↦ ConjClasses.forall_isConj.mpr fun y' h ↦ ?_
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr <|
    (isConj_mapValue_ofId_iff A).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)

/-- **Descent of a semisimple conjugacy class of the L-group.** Let `K` be an algebraically closed
extension of the algebraically closed field `k`, let `σ` have finite range, and let `V` be a
faithful finite-dimensional representation of the finite form `G ⋊ σ(W)`. If the eigenvalues on `V`
of a semisimple element `x` of `G(K) ⋊ W` lie in `k`, then an element of `G(K)` conjugates a
semisimple element of `G(k) ⋊ W` to `x`. -/
theorem IsSemisimple.exists_conj_mapValue_ofId [IsAlgClosed K] {V : Type u}
    [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra V]
    (hV : Comodule.IsFaithful (k := k)
      (H := (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra) (V := V))
    {x : LGroup σ K} (hss : IsSemisimple x)
    (hx : ∀ μ, Module.End.HasEigenvalue
      (Comodule.endOfPoint V (toFiniteForm σ.subtype_comp_rangeRestrict x).ofConv) μ →
        μ ∈ (algebraMap k K).range) :
    ∃ (y : LGroup σ k) (g : WithConv (H →ₐ[k] K)), IsSemisimple y ∧
      inl g * mapValue σ (Algebra.ofId k K) y * (inl g)⁻¹ = x := by
  let ρ := σ.range.subtype
  obtain ⟨Y, hY, hYx⟩ := ((isSemisimple_def x).mp hss).exists_isConj_mapValue_ofId hV hx
  obtain ⟨G, hG⟩ := isConj_iff.mp hYx
  obtain ⟨⟨g, δ⟩, rfl⟩ := ConstantGroup.semidirectPoint_surjective ρ G
  -- Absorb the constant factor `δ` of the conjugating element into the point over `k`.
  obtain ⟨⟨n, γ⟩, hn⟩ := ConstantGroup.semidirectPoint_surjective ρ
    (ConstantGroup.semidirectPoint ρ k (inr δ) * Y * (ConstantGroup.semidirectPoint ρ k (inr δ))⁻¹)
  have hmap : ConstantGroup.semidirectPoint ρ K ⟨AlgHom.mapValue (Algebra.ofId k K) n, γ⟩ =
      AlgHom.mapValue (Algebra.ofId k K) (ConstantGroup.semidirectPoint ρ k ⟨n, γ⟩) :=
    (ConstantGroup.mapValue_semidirectPoint ρ _ ⟨n, γ⟩).symm
  have key : (inl g * ⟨AlgHom.mapValue (Algebra.ofId k K) n, γ⟩ * (inl g)⁻¹ : LGroup ρ K) =
      ⟨x.left, σ.rangeRestrict x.right⟩ := by
    apply ConstantGroup.semidirectPoint_injective ρ
    rw [← toFiniteForm_apply σ.subtype_comp_rangeRestrict, ← hG, mk_eq_inl_mul_inr δ g]
    simp only [map_mul, map_inv, mul_inv_rev, hmap, hn, ConstantGroup.mapValue_semidirectPoint_inr,
      mul_assoc]
  have hγ : γ = σ.rangeRestrict x.right := by
    simpa using congrArg SemidirectProduct.right key
  subst hγ
  refine ⟨⟨n, x.right⟩, g, ?_, ?_⟩
  · rw [isSemisimple_def, toFiniteForm_apply, hn, isSemisimplePoint_conj_iff]
    exact hY
  · refine SemidirectProduct.ext ?_ (by simp)
    have hl := congrArg SemidirectProduct.left key
    have hact : pointsAction ρ K (σ.rangeRestrict x.right) = pointsAction σ K x.right :=
      pointsAction_congr (by simp only [ρ, Subgroup.subtype_apply, MonoidHom.coe_rangeRestrict]) K
    simpa [hact] using hl

/-- **The semisimple conjugacy classes of the L-group that are defined over a smaller field.** Let
`K` be an algebraically closed extension of the algebraically closed field `k`, and let `σ` have
finite range. A semisimple element of `G(K) ⋊ W` is conjugate to an element of `G(k) ⋊ W` exactly
when its eigenvalues on one faithful finite-dimensional representation of the finite form `G ⋊ σ(W)`
lie in `k`. -/
theorem IsSemisimple.exists_isConj_mapValue_ofId_iff [IsAlgClosed K] {V : Type u}
    [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra V]
    (hV : Comodule.IsFaithful (k := k)
      (H := (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra) (V := V))
    {x : LGroup σ K} (hss : IsSemisimple x) :
    (∃ y : LGroup σ k, IsConj (mapValue σ (Algebra.ofId k K) y) x) ↔
      ∀ μ, Module.End.HasEigenvalue
        (Comodule.endOfPoint V (toFiniteForm σ.subtype_comp_rangeRestrict x).ofConv) μ →
          μ ∈ (algebraMap k K).range := by
  refine ⟨fun ⟨y, hy⟩ μ hμ ↦ mem_range_algebraMap_of_hasEigenvalue_endOfPoint
    (y := toFiniteForm σ.subtype_comp_rangeRestrict y) ?_ hμ, fun hx ↦ ?_⟩
  · rw [mapValue_toFiniteForm]
    exact MonoidHom.map_isConj _ hy
  · obtain ⟨y, g, -, h⟩ := hss.exists_conj_mapValue_ofId hV hx
    exact ⟨y, isConj_iff.mpr ⟨inl g, h⟩⟩

/-- **The conjugacy class of the L-group over the smaller field.** Let `K` be an algebraically
closed extension of the algebraically closed field `k`, and let `σ` have finite range. If the
eigenvalues of a semisimple element `x` of `G(K) ⋊ W` on a faithful finite-dimensional
representation of the finite form `G ⋊ σ(W)` lie in `k`, then the conjugacy class of `x` is the
image of exactly one conjugacy class of `G(k) ⋊ W`. This class is semisimple, by
`IsSemisimple.exists_conj_mapValue_ofId`. -/
theorem IsSemisimple.existsUnique_conjClasses_map_eq [IsAlgClosed K] {V : Type u}
    [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra V]
    (hV : Comodule.IsFaithful (k := k)
      (H := (ConstantGroup.action σ.range.subtype).coordinateHopfAlgebra) (V := V))
    {x : LGroup σ K} (hss : IsSemisimple x)
    (hx : ∀ μ, Module.End.HasEigenvalue
      (Comodule.endOfPoint V (toFiniteForm σ.subtype_comp_rangeRestrict x).ofConv) μ →
        μ ∈ (algebraMap k K).range) :
    ∃! c : ConjClasses (LGroup σ k),
      c.map (mapValue σ (Algebra.ofId k K)) = ConjClasses.mk x := by
  -- `G` is a closed subgroup of the finite form, which is of finite type.
  have := hV.finiteType
  have : Algebra.FiniteType k H := .of_surjective
    (ConstantGroup.action σ.range.subtype).coordinateInl.hom.toAlgHom
    (ConstantGroup.action σ.range.subtype).coordinateInl_surjective
  obtain ⟨y, hy⟩ := (hss.exists_isConj_mapValue_ofId_iff hV).mpr hx
  have hmap : (ConjClasses.mk y).map (mapValue σ (Algebra.ofId k K)) = ConjClasses.mk x :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr hy
  exact ⟨.mk y, hmap, fun _ hc ↦
    conjClasses_map_mapValue_ofId_injective K (hc.trans hmap.symm)⟩

end TauCeti.Langlands.LGroup
