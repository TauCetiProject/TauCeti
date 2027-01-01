/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.LGroup
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Geometric L-homomorphisms

Let `E` be a topological field of characteristic zero, let `W` act on two affine groups `G₁` and
`G₂` over `E` through finite quotients, and let `q` be a real number. An L-homomorphism `(f, a)`
from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` is *geometric* relative to `q` if `w ↦ (a(w), w)`, the restriction
of its point homomorphism to `W`, is geometric: every `(a(w), w)` has Weil `q`-numbers of integer
weights as eigenvalues on the algebraic representations of the finite forms of `G₂(E) ⋊ W`.

For `q > 1`, this is exactly the condition under which the L-homomorphism maps mixed elements to
mixed elements, and so geometric parameters to geometric parameters. It is needed: if `f` is
trivial and `a` is an unramified cocycle, then the composite with every parameter is `w ↦ (a(w), w)`
itself, which can have any eigenvalues at a Frobenius element. It holds if `a` has finitely many
values, and so for an L-homomorphism that is induced by an algebraic homomorphism of finite forms.
If moreover `f` is a closed immersion, then geometric parameters are detected after composition.

The proof uses that if `w ^ n` acts trivially on the source `G₁`, then `(a(w), w) ^ n` commutes with
the images of the points of `G₁`. So the image of `(h, w) ^ n` is the product of two commuting
elements, the image of a point of `G₁` and `(a(w), w) ^ n`.

## Main definitions

* `TauCeti.Langlands.LHom.IsGeometric`: geometric L-homomorphisms.

## Main results

* `TauCeti.Langlands.LHom.isMixed_pointHom` and
  `TauCeti.Langlands.LHom.isMixed_pointHom_iff_of_surjective`: the images of mixed elements.
* `TauCeti.Langlands.LHom.isGeometric_iff_forall_isMixed`: for `q > 1`, an L-homomorphism is
  geometric exactly when its point homomorphism preserves mixed elements.
* `TauCeti.Langlands.LHom.IsGeometric.isGeometricHom_pointHom_comp` and
  `TauCeti.Langlands.LHom.IsGeometric.isGeometricHom_pointHom_comp_iff_of_surjective`: composition
  of parameters with a geometric L-homomorphism.
* `TauCeti.Langlands.LHom.isGeometric_of_finite_range_cocycle`: L-homomorphisms whose cocycle has
  finitely many values are geometric, for `q > 1`.
* `TauCeti.Langlands.LHom.isGeometric_id_iff`, `TauCeti.Langlands.LHom.IsGeometric.comp`,
  `TauCeti.Langlands.LHom.isGeometric_smul_iff`, `TauCeti.Langlands.LHom.IsGeometric.comap`,
  `TauCeti.Langlands.LHom.isGeometric_baseChange_iff`: identities, composites, conjugates,
  pull-backs and base change.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [Algebra ℚ E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {q : ℝ}

variable [Finite τ.range]

/-- **L-homomorphisms preserve mixed elements** `x = (h, w)` for which the image `(a(w), w)` of
`(1, w)` is mixed, where `a` is the cocycle of the L-homomorphism. -/
theorem isMixed_pointHom [Finite σ.range] (φ : LHom σ τ) {x : LGroup σ E}
    (hφ : LGroup.IsMixed q (φ.pointHom (inr x.right))) (hx : LGroup.IsMixed q x) :
    LGroup.IsMixed q (φ.pointHom x) := by
  have hq := zero_le_one.trans hx.one_lt.le
  -- For the order `n` of the action of `w` on the source, `x ^ n` acts trivially on the source.
  have hn := (σ.orderOf_apply_pos_of_finite_range x.right).ne'
  have hw := pow_orderOf_eq_one (σ x.right)
  rw [← LGroup.isMixed_pow_iff hn hq, pointHom_pow_eq]
  refine .mul_of_commute ?_ ((LGroup.isMixed_pow_iff hn hq _).mpr hφ)
    (φ.commute_pointHom_inl_pointHom_inr_pow hw _)
  rw [pointHom_inl, LGroup.isMixed_inl_iff]
  exact ((LGroup.isMixed_iff_of_map_right_eq_one (by rw [pow_right, map_pow, hw])).mp
    ((LGroup.isMixed_pow_iff hn hq x).mpr hx)).mapDomain _

/-- **Closed immersions detect mixed elements.** Let `(f, a)` be an L-homomorphism for which `f` is
a closed immersion, and let `x = (h, w)` be an element for which the image `(a(w), w)` of `(1, w)`
is mixed. Then `x` is mixed exactly when its image is. -/
theorem isMixed_pointHom_iff_of_surjective [Finite σ.range] (φ : LHom σ τ)
    (hf : Function.Surjective φ.hom.hom) {x : LGroup σ E}
    (hφ : LGroup.IsMixed q (φ.pointHom (inr x.right))) :
    LGroup.IsMixed q (φ.pointHom x) ↔ LGroup.IsMixed q x := by
  refine ⟨fun hx ↦ ?_, φ.isMixed_pointHom hφ⟩
  have hq := zero_le_one.trans hx.one_lt.le
  have hn := (σ.orderOf_apply_pos_of_finite_range x.right).ne'
  have hw := pow_orderOf_eq_one (σ x.right)
  have hcomm := φ.commute_pointHom_inl_pointHom_inr_pow hw (x ^ orderOf (σ x.right)).left
  rw [← LGroup.isMixed_pow_iff hn hq,
    LGroup.isMixed_iff_of_map_right_eq_one (by rw [pow_right, map_pow, hw]),
    ← HopfAlgebra.isMixedPoint_mapDomain_iff_of_surjective hf, ← LGroup.isMixed_inl_iff (σ := τ),
    ← pointHom_inl, eq_mul_inv_of_mul_eq (φ.pointHom_pow_eq x _).symm]
  refine ((LGroup.isMixed_pow_iff hn hq _).mpr hx).mul_of_commute
    ((LGroup.isMixed_inv_iff _).mpr ((LGroup.isMixed_pow_iff hn hq _).mpr hφ)) ?_
  rw [pointHom_pow_eq]
  exact (hcomm.mul_left (.refl _)).inv_right

/-- An L-homomorphism `(f, a)` is *geometric* relative to `q` if the restriction `w ↦ (a(w), w)` of
its point homomorphism to `W` is geometric. -/
def IsGeometric (φ : LHom σ τ) (q : ℝ) : Prop :=
  LGroup.IsGeometricHom ((φ.pointHom : LGroup σ E →* LGroup τ E).comp inr) q

/-- The definition of geometric L-homomorphisms by the restriction of the point homomorphism. -/
theorem isGeometric_def {φ : LHom σ τ} : φ.IsGeometric q ↔
    LGroup.IsGeometricHom ((φ.pointHom : LGroup σ E →* LGroup τ E).comp inr) q :=
  .rfl

/-- An L-homomorphism is geometric exactly when all values of its point homomorphism on `W` are
mixed. -/
theorem isGeometric_iff {φ : LHom σ τ} :
    φ.IsGeometric q ↔ ∀ w : W, LGroup.IsMixed q (φ.pointHom (inr w)) :=
  LGroup.isGeometricHom_iff

/-- The base `q` of a geometric L-homomorphism is greater than `1`. -/
theorem IsGeometric.one_lt {φ : LHom σ τ} (hφ : φ.IsGeometric q) : 1 < q :=
  LGroup.IsGeometricHom.one_lt hφ

/-- **Geometric L-homomorphisms preserve mixed elements.** -/
theorem IsGeometric.isMixed_pointHom [Finite σ.range] {φ : LHom σ τ} (hφ : φ.IsGeometric q)
    {x : LGroup σ E} (hx : LGroup.IsMixed q x) : LGroup.IsMixed q (φ.pointHom x) :=
  φ.isMixed_pointHom (isGeometric_iff.mp hφ x.right) hx

/-- **The characterization of geometric L-homomorphisms.** For `q > 1`, an L-homomorphism is
geometric exactly when its point homomorphism preserves mixed elements. -/
theorem isGeometric_iff_forall_isMixed [Finite σ.range] (hq : 1 < q) {φ : LHom σ τ} :
    φ.IsGeometric q ↔
      ∀ x : LGroup σ E, LGroup.IsMixed q x → LGroup.IsMixed q (φ.pointHom x) :=
  ⟨fun hφ _ ↦ hφ.isMixed_pointHom, fun h ↦
    isGeometric_iff.mpr fun w ↦ h _ ((LGroup.isMixed_inr_iff w).mpr hq)⟩

/-! ### Composition with parameters -/

section Parameter

variable {Γ : Type*} [Monoid Γ] {f : Γ →* LGroup σ E} {φ : LHom σ τ} [Finite σ.range]

/-- **The composite of a geometric parameter with a geometric L-homomorphism is geometric.** -/
theorem IsGeometric.isGeometricHom_pointHom_comp (hφ : φ.IsGeometric q)
    (hf : LGroup.IsGeometricHom f q) :
    LGroup.IsGeometricHom ((φ.pointHom : LGroup σ E →* LGroup τ E).comp f) q :=
  LGroup.isGeometricHom_iff.mpr fun γ ↦ hφ.isMixed_pointHom (hf.isMixed γ)

/-- **Closed immersions detect geometric parameters.** Let the homomorphism of affine groups of a
geometric L-homomorphism be a closed immersion. Then a parameter is geometric exactly when its
composite with the L-homomorphism is. -/
theorem IsGeometric.isGeometricHom_pointHom_comp_iff_of_surjective (hφ : φ.IsGeometric q)
    (hs : Function.Surjective φ.hom.hom) :
    LGroup.IsGeometricHom ((φ.pointHom : LGroup σ E →* LGroup τ E).comp f) q ↔
      LGroup.IsGeometricHom f q := by
  rw [LGroup.isGeometricHom_iff, LGroup.isGeometricHom_iff]
  exact forall_congr' fun γ ↦
    φ.isMixed_pointHom_iff_of_surjective hs (isGeometric_iff.mp hφ (f γ).right)

end Parameter

/-! ### Examples and operations -/

/-- **L-homomorphisms whose cocycle has finitely many values are geometric**, for `q > 1`. This
applies if the L-homomorphism is induced by an algebraic homomorphism of finite forms. -/
theorem isGeometric_of_finite_range_cocycle (hq : 1 < q) {φ : LHom σ τ}
    (hφ : (Set.range φ.cocycle).Finite) : φ.IsGeometric q :=
  isGeometric_iff.mpr fun w ↦ LGroup.isMixed_of_finite_image_left hq
    (S := ((φ.pointHom : LGroup σ E →* LGroup τ E).comp inr).range)
    (hφ.subset (by rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, by simp⟩)) ⟨w, rfl⟩

/-- The L-homomorphism of an equivariant homomorphism of affine groups is geometric exactly relative
to the real numbers `q > 1`. -/
@[simp]
theorem isGeometric_ofEquivariant_iff (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant f hf).IsGeometric q ↔ 1 < q := by
  simp [isGeometric_iff]

/-- The identity is geometric exactly relative to the real numbers `q > 1`. -/
@[simp]
theorem isGeometric_id_iff [Finite σ.range] : (LHom.id σ).IsGeometric q ↔ 1 < q := by
  simp [isGeometric_iff]

/-- The L-homomorphism `(1, a)` of a cocycle is geometric exactly when `w ↦ (a(w), w)` is. For
example, for the trivial action of `W` on `𝔾ₘ` this says that all values of the character `a` are
Weil `q`-numbers of integer weights. -/
theorem isGeometric_ofCocycle_iff (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    (ofCocycle σ a ha).IsGeometric q ↔ ∀ w, LGroup.IsMixed q (⟨a w, w⟩ : LGroup τ E) := by
  simp only [isGeometric_iff, pointHom_ofCocycle_apply, right_inr]

/-- **Composites of geometric L-homomorphisms are geometric.** -/
theorem IsGeometric.comp [Finite υ.range] {ψ : LHom τ υ} {φ : LHom σ τ} (hψ : ψ.IsGeometric q)
    (hφ : φ.IsGeometric q) : (ψ.comp φ).IsGeometric q :=
  isGeometric_iff.mpr fun w ↦ by
    rw [pointHom_comp]
    exact hψ.isMixed_pointHom (isGeometric_iff.mp hφ w)

/-- Conjugate L-homomorphisms are both geometric or both not geometric. -/
@[simp]
theorem isGeometric_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) : (g • φ).IsGeometric q ↔ φ.IsGeometric q := by
  simp only [isGeometric_iff, pointHom_smul_apply, LGroup.isMixed_conj_iff]

/-- **Pull-backs of geometric L-homomorphisms are geometric.** This applies to inflation from the
Galois form to the Weil form and to restriction to a place. -/
theorem IsGeometric.comap {W' : Type*} [Group W'] [TopologicalSpace W'] {ι : W' →ₜ* W}
    {φ : LHom σ τ} (hφ : φ.IsGeometric q) : (φ.comap ι).IsGeometric q :=
  isGeometric_iff.mpr fun w ↦ by
    have h := map_pointHom_comap_apply φ ι (inr w)
    rw [LGroup.map_inr] at h
    refine (LGroup.isMixed_map_iff_of_surjective (σ' := τ) (φ := 𝟙 B) (f := (ι : W' →* W))
      (x := (φ.comap ι).pointHom (inr w)) (fun _ ↦ by simp) Function.surjective_id).mp ?_
    rw [h]
    exact isGeometric_iff.mp hφ (ι w)

/-- Base change along an extension of fields does not change whether an L-homomorphism is geometric.
The map `E → E'` need not be continuous, provided that the base change of the cocycle is. -/
@[simp]
theorem isGeometric_baseChange_iff (E' : Type u) [Field E'] [Algebra ℚ E'] [TopologicalSpace E']
    [IsTopologicalSemiring E'] [Algebra E E'] {φ : LHom σ τ}
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} :
    (φ.baseChange E' h).IsGeometric q ↔ φ.IsGeometric q := by
  rw [isGeometric_iff, isGeometric_iff]
  refine forall_congr' fun w ↦ ?_
  have hw := φ.pointHom_baseChange_apply E' (h := h) (inr w)
  rw [LGroup.baseChange_inr] at hw
  rw [hw, LGroup.isMixed_baseChange_iff]

end TauCeti.Langlands.LHom
