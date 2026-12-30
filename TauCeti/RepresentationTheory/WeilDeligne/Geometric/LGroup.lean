/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Mixed
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.GroupValued

/-!
# Geometric parameters with values in an L-group

Let a group `W` act on an affine group `G = Spec H` over a field through a homomorphism
`σ : W →* Aut H` with finite range, let `K` be a field of characteristic zero, and let `f` be a
homomorphism from a group `Γ` to the L-group `G(K) ⋊ W`. Following Ciubotaru and Harris, `f` is
*geometric* relative to a real number `q` (`TauCeti.Langlands.LGroup.IsGeometricHom`) if all its
values are mixed: on every algebraic representation of a finite form `G ⋊ Q` of the L-group, every
eigenvalue of every `f γ` is a Weil `q`-number of some integer weight. In the main example `Γ = W`
is the Weil group of a local field with residue field of cardinality `q`, the group `G` is the dual
group of a reductive group, and `f` is a section of the projection to `W`. The definition does not
use that `f` is a section, or that its values are semisimple.

The results of `TauCeti.RepresentationTheory.WeilDeligne.Geometric.GroupValued`, on homomorphisms to
the points of an affine group, apply to the composite of `f` with the map to any finite form. The
condition does not depend on the finite form, and for `q > 1` it can be tested on any one faithful
representation of a finite form. Let `d` be a homomorphism on `Γ`, such as the degree, and let `f`
have finitely many `G(K)`-coordinates on its kernel. This is the condition of finite inertia image,
and it does not mention a finite form. Then geometricity can be tested at one element `Φ`, such as a
Frobenius lift, for which `d Φ` generates the image of `d`, and the weights of `f γ` depend only on
`d γ`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsGeometricHom`: geometric homomorphisms to an L-group.

## Main results

* `TauCeti.Langlands.LGroup.isGeometricHom_toFiniteForm_comp_iff`: independence of the finite form.
* `TauCeti.Langlands.LGroup.isGeometricHom_iff_forall_comodule` and
  `TauCeti.Langlands.LGroup.isGeometricHom_iff_of_isFaithful`: geometricity can be tested on all
  representations of one finite form or, for `q > 1`, on one that is faithful.
* `TauCeti.Langlands.LGroup.isMixed_apply_iff_of_finite_image_left`,
  `TauCeti.Langlands.LGroup.weightMultiset_endOfPoint_apply_eq_of_finite_image_left`,
  `TauCeti.Langlands.LGroup.isGeometricHom_iff_isMixed_apply` and
  `TauCeti.Langlands.LGroup.isGeometricHom_iff_isMixed_endOfPoint_apply`: independence of the
  Frobenius lift.
* `TauCeti.Langlands.LGroup.isGeometricHom_comp_iff_of_range_eq`: restriction to a subgroup such as
  the Weil group of a finite extension, with `q` replaced by a power.
* `TauCeti.Langlands.LGroup.IsGeometricHom.map_comp` and
  `TauCeti.Langlands.LGroup.isGeometricHom_map_comp_iff_of_surjective`: homomorphisms of L-groups
  preserve geometric homomorphisms, and closed immersions detect them.
* `TauCeti.Langlands.LGroup.isGeometricHom_conj_comp_iff`,
  `TauCeti.Langlands.LGroup.isGeometricHom_mapValue_comp_iff` and
  `TauCeti.Langlands.LGroup.isGeometricHom_baseChange_comp_iff`: invariance under conjugation and
  change of coefficients.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.5.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

section Monoid

variable {Γ : Type*} [Monoid Γ] {f : Γ →* LGroup σ K}

/-- A homomorphism `f` to the L-group `G(K) ⋊ W` is *geometric* relative to `q` if every value `f γ`
is mixed: on every finite-dimensional algebraic representation of a finite form of the L-group, all
its eigenvalues are Weil `q`-numbers of integer weights. -/
def IsGeometricHom (f : Γ →* LGroup σ K) (q : ℝ) : Prop :=
  ∀ γ, IsMixed q (f γ)

/-- A homomorphism to the L-group is geometric exactly when all its values are mixed. -/
theorem isGeometricHom_iff : IsGeometricHom f q ↔ ∀ γ, IsMixed q (f γ) :=
  .rfl

/-- The values of a geometric homomorphism are mixed. -/
theorem IsGeometricHom.isMixed (h : IsGeometricHom f q) (γ : Γ) : IsMixed q (f γ) :=
  h γ

/-- The base `q` of a geometric homomorphism is greater than `1`. -/
theorem IsGeometricHom.one_lt (h : IsGeometricHom f q) : 1 < q :=
  (h 1).one_lt

/-- The restriction of a geometric homomorphism along a homomorphism is geometric. -/
theorem IsGeometricHom.comp {Γ' : Type*} [Monoid Γ'] (h : IsGeometricHom f q) (ι : Γ' →* Γ) :
    IsGeometricHom (f.comp ι) q :=
  fun γ ↦ h (ι γ)

/-- Conjugate homomorphisms to the L-group are geometric together. -/
@[simp]
theorem isGeometricHom_conj_comp_iff (x : LGroup σ K) :
    IsGeometricHom ((MulAut.conj x : LGroup σ K →* LGroup σ K).comp f) q ↔ IsGeometricHom f q := by
  simp [isGeometricHom_iff]

/-- **The trivial parameter** `w ↦ (1, w)` is geometric exactly relative to the real numbers
`q > 1`. All its weights are zero, by `weightMultiset_endOfPoint_toFiniteForm_inr`. -/
@[simp]
theorem isGeometricHom_inr_iff : IsGeometricHom (inr : W →* LGroup σ K) q ↔ 1 < q := by
  simp [isGeometricHom_iff]

/-! ### Functoriality and change of coefficients -/

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ' : W' →* Aut H'}
  [Finite σ'.range] {φ : H' ⟶ H} {j : W →* W'}
  (h : ∀ w, (σ' (j w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

/-- The composite of a geometric homomorphism with a homomorphism of L-groups is geometric. -/
theorem IsGeometricHom.map_comp (hf : IsGeometricHom f q) :
    IsGeometricHom ((LGroup.map φ j h K).comp f) q :=
  fun γ ↦ (hf γ).map h

/-- The composite of a homomorphism `f` to the L-group of `G` with the homomorphism to the L-group
of `G'` given by an equivariant closed immersion `G → G'` is geometric exactly when `f` is. -/
theorem isGeometricHom_map_comp_iff_of_surjective (hφ : Function.Surjective φ.hom) :
    IsGeometricHom ((LGroup.map φ j h K).comp f) q ↔ IsGeometricHom f q :=
  forall_congr' fun _ ↦ isMixed_map_iff_of_surjective h hφ

end Map

/-- Extending the field of values does not change whether a homomorphism to the L-group is
geometric. -/
@[simp]
theorem isGeometricHom_mapValue_comp_iff {L : Type u} [Field L] [Algebra k L] [Algebra ℚ L]
    (e : K →ₐ[k] L) : IsGeometricHom ((mapValue σ e).comp f) q ↔ IsGeometricHom f q :=
  forall_congr' fun _ ↦ isMixed_mapValue_iff e

/-- **Transport of the coefficients.** A homomorphism to the L-group of `G` over `k` is geometric
exactly when its base change to an extension `K` of `k` is. For a field automorphism of `k` this is
the invariance under transport of both the group and the homomorphism. -/
@[simp]
theorem isGeometricHom_baseChange_comp_iff [Algebra ℚ k] {f : Γ →* LGroup σ k} :
    IsGeometricHom ((LGroup.baseChange σ K).comp f) q ↔ IsGeometricHom f q :=
  forall_congr' fun _ ↦ isMixed_baseChange_iff

/-! ### Independence of the finite form and of the representation -/

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ)

-- This lemma is not `@[simp]`: `simp` rewrites the carrier of `coordinateHopfAlgebra` in the type
-- of `toFiniteForm` to a tensor product, and then the lemma does not apply.
/-- **Geometricity does not depend on the finite form.** If `W` acts through a finite group `Q`,
then a homomorphism to the L-group is geometric exactly when its composite with the map to the
points of the affine group `G ⋊ Q` is geometric. -/
theorem isGeometricHom_toFiniteForm_comp_iff :
    HopfAlgebra.IsGeometricHom ((toFiniteForm h).comp f) q ↔ IsGeometricHom f q :=
  HopfAlgebra.isGeometricHom_iff.trans <| forall_congr' fun _ ↦ isMixedPoint_toFiniteForm_iff h

/-- A homomorphism to the L-group is geometric exactly when its composite with every
finite-dimensional algebraic representation of a finite form `G ⋊ Q` is a geometric
representation. -/
theorem isGeometricHom_iff_forall_comodule :
    IsGeometricHom f q ↔ ∀ (M : Type u) [AddCommGroup M] [Module k M]
      [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra M] [Module.Finite k M],
      Representation.IsGeometric
        ((Comodule.pointsRepresentation M).comp ((toFiniteForm h).comp f)) q := by
  rw [← isGeometricHom_toFiniteForm_comp_iff h, HopfAlgebra.isGeometricHom_iff_forall_comodule]

/-- **Geometricity is independent of the representation.** For `q > 1`, a homomorphism to the
L-group is geometric exactly when its composite with one faithful finite-dimensional representation
of a finite form `G ⋊ Q` is a geometric representation. -/
theorem isGeometricHom_iff_of_isFaithful {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V] [Module.Finite k V]
    (hV : Comodule.IsFaithful (k := k) (H := (ConstantGroup.action ρ).coordinateHopfAlgebra)
      (V := V)) (hq : 1 < q) :
    IsGeometricHom f q ↔ Representation.IsGeometric
      ((Comodule.pointsRepresentation V).comp ((toFiniteForm h).comp f)) q := by
  rw [← isGeometricHom_toFiniteForm_comp_iff h, HopfAlgebra.isGeometricHom_iff_of_isFaithful hV hq]

end FiniteForm

end Monoid

/-! ### Independence of the Frobenius lift -/

section Degree

variable {Γ N : Type*} [Group Γ] {f : Γ →* LGroup σ K}

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ)

omit [Finite σ.range] [Algebra ℚ K] in
/-- If a homomorphism to the L-group has finitely many `G(K)`-coordinates on a set, then its
composite with the map to a finite form has finite image on this set. -/
private theorem finite_image_toFiniteForm_comp {S : Set Γ}
    (hS : ((fun γ ↦ (f γ).left) '' S).Finite) : ((toFiniteForm h).comp f '' S).Finite := by
  rwa [MonoidHom.coe_comp, Set.image_comp, finite_image_toFiniteForm_iff, Set.image_image]

omit [Finite σ.range] in
/-- **The weights do not depend on the Frobenius lift.** If `f` has finitely many `G(K)`-coordinates
on the kernel of a homomorphism `d`, then the weights of `f γ` on a finite-dimensional
representation `M` of a finite form depend only on `d γ`. -/
theorem weightMultiset_endOfPoint_apply_eq_of_finite_image_left [MulOneClass N] {d : Γ →* N}
    (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite) {γ γ' : Γ} (hγ : d γ = d γ')
    (M : Type*) [AddCommGroup M] [Module k M]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra M] [Module.Finite k M] :
    weightMultiset q (Comodule.endOfPoint M (toFiniteForm h (f γ)).ofConv) =
      weightMultiset q (Comodule.endOfPoint M (toFiniteForm h (f γ')).ofConv) :=
  HopfAlgebra.weightMultiset_endOfPoint_apply_eq_of_finite_image_ker
    (φ := (toFiniteForm h).comp f) (finite_image_toFiniteForm_comp h hd) hγ M

end FiniteForm

/-- **Independence of the Frobenius lift.** If `f` has finitely many `G(K)`-coordinates on the
kernel of a homomorphism `d`, and `d γ = d γ'`, then `f γ` is mixed exactly when `f γ'` is. -/
theorem isMixed_apply_iff_of_finite_image_left [MulOneClass N] {d : Γ →* N}
    (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite) {γ γ' : Γ} (hγ : d γ = d γ') :
    IsMixed q (f γ) ↔ IsMixed q (f γ') := by
  rw [isMixed_def, isMixed_def]
  exact HopfAlgebra.isMixedPoint_apply_iff_of_finite_image_ker
    (φ := (toFiniteForm σ.subtype_comp_rangeRestrict).comp f)
    (finite_image_toFiniteForm_comp _ hd) hγ

variable [Group N] {d : Γ →* N} {Φ : Γ}

/-- **Geometricity is tested on one Frobenius lift.** Let `f` have finitely many `G(K)`-coordinates
on the kernel of a homomorphism `d`, and let `Φ` be an element for which `d Φ` generates the image
of `d`. Then `f` is geometric exactly when `f Φ` is mixed. -/
theorem isGeometricHom_iff_isMixed_apply (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite)
    (hΦ : d.range = Subgroup.zpowers (d Φ)) : IsGeometricHom f q ↔ IsMixed q (f Φ) := by
  rw [← isGeometricHom_toFiniteForm_comp_iff σ.subtype_comp_rangeRestrict,
    HopfAlgebra.isGeometricHom_iff_isMixedPoint_apply (finite_image_toFiniteForm_comp _ hd) hΦ,
    MonoidHom.comp_apply, isMixed_def]

/-- **One faithful representation and one Frobenius lift suffice.** Let `q > 1`, let `f` have
finitely many `G(K)`-coordinates on the kernel of a homomorphism `d`, let `Φ` be an element for
which `d Φ` generates the image of `d`, and let `V` be a faithful representation of a finite form
`G ⋊ Q`. Then `f` is geometric exactly when every eigenvalue of `f Φ` on `V` is a Weil `q`-number of
some integer weight. -/
theorem isGeometricHom_iff_isMixed_endOfPoint_apply {Q : Type u} [Group Q] [Finite Q]
    {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ) {V : Type u} [AddCommGroup V] [Module k V]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V] [Module.Finite k V]
    (hV : Comodule.IsFaithful (k := k) (H := (ConstantGroup.action ρ).coordinateHopfAlgebra)
      (V := V)) (hq : 1 < q) (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite)
    (hΦ : d.range = Subgroup.zpowers (d Φ)) :
    IsGeometricHom f q ↔
      TauCeti.IsMixed q (Comodule.endOfPoint V (toFiniteForm h (f Φ)).ofConv) := by
  rw [isGeometricHom_iff_isMixed_apply hd hΦ, isMixed_iff_isMixed_endOfPoint_of_isFaithful h hV hq]

/-- **Geometricity can be tested after restriction.** Let `ι : Γ' → Γ` be a homomorphism, let `f`
have finitely many `G(K)`-coordinates on the kernel of a homomorphism `d` to a commutative group,
and let the values of `d` on `Γ'` be the `m`-th powers of its values on `Γ`, for `m ≠ 0`. For
`q ≥ 0`, the homomorphism `f` is geometric relative to `q` exactly when `f ∘ ι` is geometric
relative to `q ^ m`. For the Weil group of a finite extension of local fields, `m` is the residue
degree. -/
theorem isGeometricHom_comp_iff_of_range_eq {Γ' N : Type*} [Group Γ'] [CommGroup N] {d : Γ →* N}
    (hd : ((fun γ ↦ (f γ).left) '' (d.ker : Set Γ)).Finite) (ι : Γ' →* Γ) {m : ℕ} (hm : m ≠ 0)
    (hq : 0 ≤ q) (hι : (d.comp ι).range = (d ^ m).range) :
    IsGeometricHom (f.comp ι) (q ^ m) ↔ IsGeometricHom f q := by
  simp only [isGeometricHom_iff, MonoidHom.comp_apply]
  -- `f (ι γ')` and `f γ ^ m` are mixed together if `d (ι γ') = d γ ^ m`.
  have key {γ : Γ} {γ' : Γ'} (h : d (ι γ') = d γ ^ m) :
      IsMixed (q ^ m) (f (ι γ')) ↔ IsMixed q (f γ) := by
    rw [isMixed_apply_iff_of_finite_image_left hd (h.trans (map_pow d γ m).symm), map_pow,
      isMixed_pow_iff hm hq]
  refine ⟨fun h γ ↦ ?_, fun h γ' ↦ ?_⟩
  · obtain ⟨γ', hγ'⟩ := hι.ge ⟨γ, rfl⟩
    exact (key hγ').mp (h γ')
  · obtain ⟨γ, hγ⟩ := hι.le ⟨γ', rfl⟩
    exact (key hγ.symm).mpr (h γ)

end Degree

end TauCeti.Langlands.LGroup
