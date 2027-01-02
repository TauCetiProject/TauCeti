/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.MapNormal
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The L-group of a group action on an affine group, and its finite forms

Let `G = Spec H` be an affine group over `k`, and let a group `W` act on it through a homomorphism
`σ : W →* Aut H`. This file defines the semidirect product `G(K) ⋊ W` for a `k`-algebra `K`. When
`G` is the dual group of a reductive group over a local field, `W` is the Weil group of the field
and `K = ℂ`, this is the Weil form of the L-group. The pinned Galois action enters only through
`σ`, so the results apply to every affine group with an action.

If `σ` factors as `ρ ∘ η` through a finite group `Q`, for example the Galois group of a finite
extension that splits the reductive group, then `G ⋊ Q` is an affine group over `k`, the finite form
of the L-group. The homomorphism `(g, w) ↦ (g, η w)` compares the two. It is built from the
description `TauCeti.ConstantGroup.semidirectPoint` of the points of `G ⋊ Q`. It is the way in
which notions of algebraic groups, such as semisimplicity, are carried over to the L-group.

For a topological ring `K` the points of `G` carry the point topology. The action of `W` on `G(K)`
is jointly continuous as soon as it is trivial on an open subgroup of `W`, and then the L-group is a
topological group. The projection to `W` is continuous and open and `G(K)` is closed in the L-group
if `W` is Hausdorff, by the general results on topological semidirect products
(`SemidirectProduct.isOpenMap_rightHom`, `SemidirectProduct.isClosedEmbedding_inl_iff`). If `W` acts
trivially, the L-group is the product `G(K) × W`, by `SemidirectProduct.continuousMulEquivProd` and
`TauCeti.CommHopfAlgCat.pointsAction_one`.

## Main definitions

* `TauCeti.Langlands.LGroup`: the semidirect product `G(K) ⋊ W`.
* `TauCeti.Langlands.LGroup.crossedCocycle`: the crossed cocycle `w ↦ (ρ (1, w)).left` of a
  homomorphism `ρ` of L-groups over `W`.
* `TauCeti.Langlands.LGroup.map`: the homomorphism of L-groups induced by an equivariant
  homomorphism of affine groups, and `TauCeti.Langlands.LGroup.mapKer`, its restriction to the
  kernels `G(K)` of the projections.
* `TauCeti.Langlands.LGroup.congr`: the isomorphism of L-groups induced by an equivariant
  isomorphism of affine groups.
* `TauCeti.Langlands.LGroup.toFiniteForm`: the homomorphism from `G(K) ⋊ W` to the `K`-points of
  the affine group `G ⋊ Q`.
* `TauCeti.Langlands.LGroup.representation`: the representation of the group `G(K) ⋊ Q` attached to
  an algebraic representation of `G ⋊ Q`.

## Main results

* `TauCeti.Langlands.LGroup.conj_inl_left`: conjugation by `G(K)` on the component of `w` is
  twisted conjugation on `G(K)`.
* `TauCeti.Langlands.LGroup.isTopologicalGroup`: the L-group is a topological group if an open
  subgroup of `W` acts trivially, in particular if `W` acts through a continuous homomorphism to a
  discrete group (`TauCeti.Langlands.LGroup.isTopologicalGroup_comp`) or trivially
  (`TauCeti.Langlands.LGroup.isTopologicalGroup_one`).
* `TauCeti.Langlands.LGroup.map_injective` and `TauCeti.Langlands.LGroup.isEmbedding_map`: the
  homomorphism of L-groups is injective, or a topological embedding, if `G(K) → G'(K)` and `W → W'`
  are.
* `TauCeti.Langlands.LGroup.exists_map_comp_eq_iff`: the homomorphisms to the L-group of `G'` which
  factor through the L-group of `G`, if `G(K) → G'(K)` and `W → W'` are injective.
* `TauCeti.Langlands.LGroup.map_surjective`: the homomorphism of L-groups is surjective if the maps
  on `K`-points and `W → W'` are surjective.
* `TauCeti.Langlands.LGroup.map_id_left_surjective`: restriction of the action along a surjection
  `W → W'` gives a surjection of L-groups.
* `TauCeti.Langlands.LGroup.existsUnique_map_eq`: if `G(K) → G'(K)` is bijective, then the L-group
  of `G` is the pullback of that of `G'` along `W → W'`.
* `TauCeti.Langlands.LGroup.map_congr_eq_conj`: for conjugate homomorphisms `W → W'`, the
  homomorphisms of L-groups differ by conjugation.
* `TauCeti.Langlands.LGroup.ker_map`: for a closed immersion of affine groups, the kernel of the
  homomorphism of L-groups is the kernel on `W`.
* `TauCeti.Langlands.LGroup.commute_inl_inr_of_mem_ker`: an element of `W` that acts trivially on
  the affine group commutes with its points.
* `TauCeti.Langlands.LGroup.toFiniteForm_inl_injective`: the comparison with a finite form is
  injective on `G(K)`.
* `TauCeti.Langlands.LGroup.ker_toFiniteForm`: the kernel of the comparison with a finite form is
  the kernel of `W → Q`.
* `TauCeti.Langlands.LGroup.toFiniteForm_surjective`: if the spectrum of `K` is connected, the
  comparison with the finite form `G ⋊ Q` is surjective for a surjective `W → Q`.
* `TauCeti.Langlands.LGroup.mem_range_toFiniteForm_iff`: the image of the comparison with a finite
  form, over an arbitrary algebra of coefficients.
* `TauCeti.Langlands.LGroup.finite_image_toFiniteForm_iff`: a set of elements has finite image in
  a finite form exactly when its set of `G(K)`-coordinates is finite.
* `TauCeti.Langlands.LGroup.continuous_toFiniteForm`: the comparison with a finite form is
  continuous if the kernel of `W → Q` is open.
* `TauCeti.Langlands.LGroup.representation_corestrict`: the pullback of an algebraic representation
  along a homomorphism `G ⋊ Q → G' ⋊ Q'` of affine groups that is given on the groups `G(K) ⋊ Q` and
  `G'(K) ⋊ Q'` by a homomorphism `m`, for example `LGroup.map`
  (`TauCeti.Langlands.LGroup.mapDomain_restrictActing_comp_mapNormal_semidirectPoint_eq_map`).
* `TauCeti.Langlands.LGroup.representation_corestrict_mapNormal`: the pullback of an algebraic
  representation along an equivariant homomorphism of affine groups.

## References

* A. Borel, *Automorphic L-functions*, §2.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §2.
-/

public section

noncomputable section

open CategoryTheory Opposite WithConv SemidirectProduct TauCeti.CommHopfAlgCat Topology

namespace TauCeti.Langlands

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W]

/-- **The L-group** `G(K) ⋊ W` of an affine group `G = Spec H` on which a group `W` acts through
`σ`. For the dual group `G` of a reductive group over a local field, the Weil group `W` of the field
and `K = ℂ`, this is the Weil form of the L-group. -/
abbrev LGroup (σ : W →* Aut H) (K : Type w) [CommRing K] [Algebra k K] : Type _ :=
  WithConv (H →ₐ[k] K) ⋊[pointsAction σ K] W

namespace LGroup

/-- An element of `W` that acts trivially on the affine group commutes with its points. -/
theorem commute_inl_inr_of_mem_ker {σ : W →* Aut H} {K : Type w} [CommRing K] [Algebra k K] {w : W}
    (hw : w ∈ σ.ker) (g : WithConv (H →ₐ[k] K)) : Commute (inl g : LGroup σ K) (inr w) :=
  (commute_inr_inl (by
    rw [MonoidHom.mem_ker.mp (ker_le_ker_pointsAction σ K hw), MulAut.one_apply])).symm

/-- Conjugation by `g : G(K)` on the component of `w` in the L-group is twisted conjugation
`x ↦ g x w(g)⁻¹` on `G(K)`. -/
theorem conj_inl_left {σ : W →* Aut H} {K : Type w} [CommRing K] [Algebra k K] (x : LGroup σ K)
    (g : WithConv (H →ₐ[k] K)) :
    (inl g * x * (inl g)⁻¹).left =
      g * x.left * (BialgHom.mapDomain ((σ x.right)⁻¹).asIso.hom.hom g)⁻¹ := by
  rw [← MulAut.conj_apply, SemidirectProduct.conj_inl_left, map_inv, pointsAction_apply]

section CrossedCocycle

variable {H' : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H} {τ : W →* Aut H'} {K : Type w}
  [CommRing K] [Algebra k K]

/-- The crossed cocycle `w ↦ (ρ (1, w)).left` of a homomorphism `ρ : G(K) ⋊ W → G'(K) ⋊ W` of
L-groups over `W`. -/
def crossedCocycle (ρ : LGroup σ K →* LGroup τ K) (hρ : rightHom.comp ρ = rightHom) :
    CrossedCocycle (pointsAction τ K) :=
  (CrossedCocycle.ofSemidirectHom (ρ.comp inr) (η := .id W)
    (by rw [← MonoidHom.comp_assoc, hρ, rightHom_comp_inr])).comapOfEq (.id W)
      (by simp only [MonoidHom.comp_id])

@[simp]
theorem crossedCocycle_apply (ρ : LGroup σ K →* LGroup τ K) (hρ : rightHom.comp ρ = rightHom)
    (w : W) : crossedCocycle ρ hρ w = (ρ (inr w)).left := by
  rw [crossedCocycle, CrossedCocycle.comapOfEq_apply, CrossedCocycle.ofSemidirectHom_apply,
    MonoidHom.id_apply, MonoidHom.comp_apply]

end CrossedCocycle

section Topology

/-- **The L-group is a topological group** if an open subgroup of `W` acts trivially, for example if
the action of `W` factors through a finite quotient of a Galois group. -/
theorem isTopologicalGroup {σ : W →* Aut H} [TopologicalSpace W] [IsTopologicalGroup W]
    (hσ : IsOpen (σ.ker : Set W)) (K : Type w) [CommRing K] [Algebra k K] [TopologicalSpace K]
    [IsTopologicalSemiring K] : IsTopologicalGroup (LGroup σ K) := by
  let _ : TopologicalSpace (Aut H) := ⊥
  have : DiscreteTopology (Aut H) := ⟨rfl⟩
  have h := isTopologicalGroup_comp_of_discrete (pointsAction (.id (Aut H)) K) σ
    (σ.isLocallyConstant_of_isOpen_ker hσ).continuous fun e ↦
      (BialgHom.continuous_mapDomain _).congr fun x ↦ (pointsAction_apply _ e x).symm
  rwa [← pointsAction_comp, MonoidHom.id_comp] at h

/-- The L-group is a topological group if `W` acts through a continuous homomorphism to a discrete
group, for example to the Galois group of a finite extension. -/
instance isTopologicalGroup_comp {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace W] [IsTopologicalGroup W] (ρ : Q →* Aut H) (η : W →ₜ* Q) (K : Type w)
    [CommRing K] [Algebra k K] [TopologicalSpace K] [IsTopologicalSemiring K] :
    IsTopologicalGroup (LGroup (ρ.comp (η : W →* Q)) K) :=
  isTopologicalGroup (MonoidHom.isOpen_ker_comp_left (f := (η : W →* Q))
    ((isOpen_discrete {1}).preimage η.continuous) ρ) K

/-- The L-group is a topological group if `W` acts trivially. -/
instance isTopologicalGroup_one [TopologicalSpace W] [IsTopologicalGroup W] (K : Type w)
    [CommRing K] [Algebra k K] [TopologicalSpace K] [IsTopologicalSemiring K] :
    IsTopologicalGroup (LGroup (1 : W →* Aut H) K) :=
  isTopologicalGroup (by simp) K

end Topology

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ : W →* Aut H}
  {σ' : W' →* Aut H'} (φ : H' ⟶ H) (f : W →* W')
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
  (K : Type w) [CommRing K] [Algebra k K]

/-- **Functoriality of the L-group.** A homomorphism of affine groups `G ⟶ G'`, given by `φ` on
coordinate rings, that is equivariant along `f : W →* W'` induces the homomorphism
`(g, w) ↦ (φ g, f w)` of L-groups. For `φ = 𝟙 H` and `f` the inclusion of the Weil group of an
extension this is the restriction of the L-group to the extension. -/
def map : LGroup σ K →* LGroup σ' K :=
  SemidirectProduct.map (BialgHom.mapDomain φ.hom) f fun w ↦
    MonoidHom.ext (mapDomain_pointsAction φ (h w))

/-- The definition of `map`: it is the homomorphism of semidirect products given by the homomorphism
on points and `f`. -/
theorem map_def : map φ f h K = SemidirectProduct.map (BialgHom.mapDomain φ.hom) f
    (fun w ↦ MonoidHom.ext (mapDomain_pointsAction φ (h w))) :=
  (rfl)

@[simp]
theorem map_left (x : LGroup σ K) : (map φ f h K x).left = BialgHom.mapDomain φ.hom x.left :=
  SemidirectProduct.map_left ..

@[simp]
theorem map_right (x : LGroup σ K) : (map φ f h K x).right = f x.right :=
  SemidirectProduct.map_right ..

/-- On `G(K)` the homomorphism of L-groups is the homomorphism of affine groups. -/
@[simp]
theorem map_inl (g : WithConv (H →ₐ[k] K)) :
    map φ f h K (inl g) = inl (BialgHom.mapDomain φ.hom g) :=
  SemidirectProduct.map_inl ..

/-- On `W` the homomorphism of L-groups is `f`. -/
@[simp]
theorem map_inr (w : W) : map φ f h K (inr w) = inr (f w) :=
  SemidirectProduct.map_inr ..

/-- The homomorphism of L-groups is injective if `f` and the homomorphism `G(K) → G'(K)` are. For a
closed immersion `G → G'` the latter is `BialgHom.mapDomain_injective_of_surjective`. -/
theorem map_injective (hφ : Function.Injective (BialgHom.mapDomain (A := K) φ.hom))
    (hf : Function.Injective f) : Function.Injective (map φ f h K) :=
  SemidirectProduct.map_injective _ hφ hf

/-- The homomorphism of L-groups is surjective if it is surjective on `W` and on the points of the
affine group. -/
theorem map_surjective
    (hφ : Function.Surjective (BialgHom.mapDomain φ.hom : WithConv (H →ₐ[k] K) →* _))
    (hf : Function.Surjective f) : Function.Surjective (map φ f h K) :=
  SemidirectProduct.map_surjective _ hφ hf

/-- If a homomorphism of L-groups is injective on the points of the affine group, then its kernel
meets them trivially. -/
theorem disjoint_ker_map_ker_rightHom
    (hφ : Function.Injective (BialgHom.mapDomain (A := K) φ.hom)) :
    Disjoint (map φ f h K).ker (rightHom : LGroup σ K →* W).ker := by
  rw [Subgroup.disjoint_def]
  intro x hx hx'
  rw [MonoidHom.mem_ker, rightHom_eq_right] at hx'
  refine SemidirectProduct.ext (hφ ?_) (hx'.trans one_right.symm)
  rw [← map_left φ f h K x, (MonoidHom.mem_ker).mp hx, one_left, one_left, map_one]

/-- If a homomorphism of L-groups is surjective on the points of the affine group, then it maps
`G(K)` onto `G'(K)`. -/
theorem map_ker_rightHom
    (hφ : Function.Surjective (BialgHom.mapDomain φ.hom : WithConv (H →ₐ[k] K) →* _)) :
    (rightHom : LGroup σ K →* W).ker.map (map φ f h K) = (rightHom : LGroup σ' K →* W').ker := by
  rw [← range_inl_eq_ker_rightHom, ← range_inl_eq_ker_rightHom, MonoidHom.map_range]
  have : (map φ f h K).comp inl = inl.comp (BialgHom.mapDomain φ.hom) :=
    MonoidHom.ext fun g ↦ map_inl φ f h K g
  rw [this, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hφ, ← MonoidHom.range_eq_map]

/-- If the homomorphism of affine groups is a closed immersion, the kernel of the homomorphism of
L-groups is the kernel of `f`, as a subgroup of `W`. -/
theorem ker_map (hφ : Function.Surjective φ.hom) :
    (map φ f h K).ker = f.ker.map inr :=
  ker_map_of_injective_left _ _ (BialgHom.mapDomain_injective_of_surjective (A := K) φ.hom hφ)

include h in
/-- A power of `w` acts trivially on a closed subgroup `G` of `G'` if the same power of `f w` acts
trivially on `G'`. -/
theorem pow_apply_eq_one_of_surjective (hφ : Function.Surjective φ.hom) {w : W} {n : ℕ}
    (hw : σ' (f w) ^ n = 1) : σ w ^ n = 1 := by
  have : Epi φ := ConcreteCategory.epi_of_surjective φ hφ
  rw [← map_pow]
  exact map_eq_one_of_epi φ (h _) (by rw [map_pow, map_pow, hw])

/-- The identities of `G` and `W` induce the identity of the L-group. -/
@[simp]
theorem map_id : map (𝟙 H) (.id W) (fun _ ↦ by simp) K = .id (LGroup σ K) := by
  ext x : 1
  exact SemidirectProduct.ext (by simp) (by simp)

/-- If `W` acts through a surjection `f : W → W'`, then the homomorphism `(g, w) ↦ (g, f w)` of
L-groups is surjective. -/
theorem map_id_left_surjective {f : W →* W'} {σ' : W' →* Aut H} (hf : Function.Surjective f) :
    Function.Surjective (map (𝟙 H) f (σ := σ'.comp f) (σ' := σ') (fun _ ↦ by simp) K) :=
  map_surjective _ _ _ K (fun g ↦ ⟨g, by simp⟩) hf

/-- The homomorphism of L-groups induced by a composite is the composite of the induced
homomorphisms. -/
theorem map_comp_map {H'' : _root_.CommHopfAlgCat.{u} k} {W'' : Type*} [Group W'']
    {σ'' : W'' →* Aut H''} (φ' : H'' ⟶ H') (f' : W' →* W'')
    (h' : ∀ w, (σ'' (f' w)).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom) :
    (map φ' f' h' K).comp (map φ f h K) = map (φ' ≫ φ) (f'.comp f)
      (fun w ↦ by simp [reassoc_of% (h' (f w)), h w]) K := by
  ext x : 1
  exact SemidirectProduct.ext (by simp [BialgHom.mapDomain_comp]) (by simp)

/-- The homomorphism of L-groups induced by an equivariant homomorphism is continuous. -/
theorem continuous_map [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace W']
    (hf : Continuous f) : Continuous (map φ f h K) :=
  SemidirectProduct.continuous_map (BialgHom.continuous_mapDomain _) hf

/-- The homomorphism of L-groups is an embedding if `f` and the homomorphism `G(K) → G'(K)` are. For
a closed immersion `G → G'` the latter is `BialgHom.isEmbedding_mapDomain_of_surjective`. -/
theorem isEmbedding_map [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace W']
    (hφ : IsEmbedding (BialgHom.mapDomain (A := K) φ.hom)) (hf : IsEmbedding f) :
    IsEmbedding (map φ f h K) :=
  SemidirectProduct.isEmbedding_map hφ hf

/-- An element of the L-group of `G'` comes from the L-group of `G` exactly when its
`G'(K)`-coordinate comes from `G(K)` and its `W'`-coordinate comes from `W`. -/
theorem mem_range_map_iff {y : LGroup σ' K} :
    y ∈ (map φ f h K).range ↔
      y.left ∈ (BialgHom.mapDomain (A := K) φ.hom).range ∧ y.right ∈ f.range :=
  SemidirectProduct.mem_range_map_iff _

/-- Let `G(K) → G'(K)` be injective, for example for a closed subgroup `G` of `G'`, and let `f` be
injective. A homomorphism to the L-group of `G'` factors through the L-group of `G` exactly when its
`G'(K)`-coordinates lie in the image of `G(K)` and its `W'`-coordinates lie in the image of `W`. -/
theorem exists_map_comp_eq_iff {M : Type*} [Monoid M]
    (hφ : Function.Injective (BialgHom.mapDomain (A := K) φ.hom)) (hf : Function.Injective f)
    {ρ : M →* LGroup σ' K} :
    (∃ θ : M →* LGroup σ K, (map φ f h K).comp θ = ρ) ↔
      ∀ x, (ρ x).left ∈ (BialgHom.mapDomain (A := K) φ.hom).range ∧ (ρ x).right ∈ f.range := by
  simp_rw [← mem_range_map_iff φ f h K]
  exact ⟨by rintro ⟨θ, rfl⟩ x; exact ⟨θ x, rfl⟩, fun hρ ↦
    ((ρ.existsUnique_comp_eq_iff_of_injective _ (map_injective φ f h K hφ hf)).mpr hρ).exists⟩

/-- **Pullback of L-groups.** If the homomorphism `G(K) → G'(K)` is bijective, for example for the
identity of `G`, then the L-group of `G` is the pullback of the L-group of `G'` along `f`. -/
theorem existsUnique_map_eq (hφ : Function.Bijective (BialgHom.mapDomain (A := K) φ.hom))
    {x : LGroup σ' K} {w : W} (hx : x.right = f w) :
    ∃! y : LGroup σ K, map φ f h K y = x ∧ y.right = w :=
  SemidirectProduct.existsUnique_map_eq _ hφ hx

/-- The homomorphism of L-groups sends the kernel `G(K)` of the projection to `W` to the kernel
`G'(K)` of the projection to `W'`. This is its restriction to these subgroups. -/
def mapKer : (rightHom : LGroup σ K →* W).ker →* (rightHom : LGroup σ' K →* W').ker :=
  (map φ f h K).restrict (M' := (rightHom : LGroup σ K →* W).ker.toSubmonoid)
    (N' := (rightHom : LGroup σ' K →* W').ker.toSubmonoid) fun x hx ↦ by
      have hx' : x.right = 1 := by simpa using hx
      simp [hx']

@[simp]
theorem coe_mapKer (x : (rightHom : LGroup σ K →* W).ker) :
    (mapKer φ f h K x : LGroup σ' K) = map φ f h K x :=
  (rfl)

/-- The identities of `G` and `W` induce the identity of `G(K)`. -/
@[simp]
theorem mapKer_id :
    mapKer (𝟙 H) (.id W) (fun _ ↦ by simp) K = .id (rightHom : LGroup σ K →* W).ker :=
  MonoidHom.ext fun x ↦ Subtype.ext <| by simp

/-- The homomorphism on kernels induced by a composite is the composite of the induced
homomorphisms. -/
@[simp]
theorem mapKer_mapKer {H'' : _root_.CommHopfAlgCat.{u} k} {W'' : Type*} [Group W'']
    {σ'' : W'' →* Aut H''} (φ' : H'' ⟶ H') (f' : W' →* W'')
    (h' : ∀ w, (σ'' (f' w)).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom)
    (x : (rightHom : LGroup σ K →* W).ker) :
    mapKer φ' f' h' K (mapKer φ f h K x) = mapKer (φ' ≫ φ) (f'.comp f)
      (fun w ↦ by simp [reassoc_of% (h' (f w)), h w]) K x :=
  Subtype.ext <| by simpa using DFunLike.congr_fun (map_comp_map φ f h K φ' f' h') (x : LGroup σ K)

end Map

section Congr

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {σ : W →* Aut H}
  {σ' : W' →* Aut H'} (e : H ≅ H') (f : W ≃* W')
  (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (f w)).asIso.hom)
  (K : Type w) [CommRing K] [Algebra k K]

/-- **Isomorphic actions have isomorphic L-groups.** Let `e : H ≅ H'` be an isomorphism of
coordinate rings, so an isomorphism of affine groups `G' ≅ G`, that is equivariant along
`f : W ≃* W'`. Then its inverse `G ≅ G'` and `f` give the isomorphism `(g, w) ↦ (e⁻¹ g, f w)` of
L-groups. -/
def congr : LGroup σ K ≃* LGroup σ' K :=
  (map e.inv f (fun w ↦ by exact (CommSq.mk (h w).symm).horiz_inv.w.symm) K).toMulEquiv
    (map e.hom f.symm (fun w ↦ by simpa using h (f.symm w)) K)
    (by simp [map_comp_map]) (by simp [map_comp_map])

/-- The isomorphism of L-groups is the homomorphism of L-groups induced by the inverse of `e`. -/
theorem congr_apply (x : LGroup σ K) :
    congr e f h K x =
      map e.inv f (fun w ↦ by exact (CommSq.mk (h w).symm).horiz_inv.w.symm) K x :=
  (rfl)

@[simp]
theorem congr_left (x : LGroup σ K) :
    (congr e f h K x).left = BialgHom.mapDomain e.inv.hom x.left := by
  rw [congr_apply, map_left]

@[simp]
theorem congr_right (x : LGroup σ K) : (congr e f h K x).right = f x.right := by
  rw [congr_apply, map_right, MonoidHom.coe_ofClass]

/-- On `G(K)` the isomorphism of L-groups is the isomorphism of affine groups given by the inverse
of `e`. -/
@[simp]
theorem congr_inl (g : WithConv (H →ₐ[k] K)) :
    congr e f h K (inl g) = inl (BialgHom.mapDomain e.inv.hom g) := by
  rw [congr_apply, map_inl]

/-- On `W` the isomorphism of L-groups is `f`. -/
@[simp]
theorem congr_inr (w : W) : congr e f h K (inr w) = inr (f w) := by
  rw [congr_apply, map_inr, MonoidHom.coe_ofClass]

/-- The inverse of the isomorphism of L-groups is the isomorphism given by the inverses. -/
@[simp]
theorem congr_symm : (congr e f h K).symm = congr e.symm f.symm (fun w ↦ by
    simpa using (CommSq.mk (h (f.symm w)).symm).horiz_inv.w.symm) K :=
  MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).mpr <| SemidirectProduct.ext
    (by ext a; simp)
    (by simp)

/-- The identities of `G` and `W` induce the identity of the L-group. -/
@[simp]
theorem congr_refl : congr (Iso.refl H) (.refl W) (fun _ ↦ by simp) K = .refl (LGroup σ K) :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

/-- The isomorphism of L-groups induced by a composite is the composite of the induced
isomorphisms. -/
@[simp]
theorem congr_trans {H'' : _root_.CommHopfAlgCat.{u} k} {W'' : Type*} [Group W'']
    {σ'' : W'' →* Aut H''} (e' : H' ≅ H'') (f' : W' ≃* W'')
    (h' : ∀ w, (σ' w).asIso.hom ≫ e'.hom = e'.hom ≫ (σ'' (f' w)).asIso.hom) :
    (congr e f h K).trans (congr e' f' h' K) = congr (e ≪≫ e') (f.trans f')
      (fun w ↦ by simp [reassoc_of% (h w), h']) K :=
  MulEquiv.ext fun _ ↦ SemidirectProduct.ext (by simp [BialgHom.mapDomain_comp]) (by simp)

/-- If `f` is continuous, then the isomorphism of L-groups is continuous. By `congr_symm` its
inverse is continuous if `f.symm` is. -/
theorem continuous_congr [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace W']
    (hf : Continuous f) : Continuous (congr e f h K) :=
  (continuous_map e.inv f.toMonoidHom _ K hf).congr fun x ↦ (congr_apply e f h K x).symm

/-- Let `W'` act on `G`, and let `W` act through `f₂` and through its conjugate `f₁ = γ⁻¹ f₂ γ` for
an element `γ` of `W'`. Then the action of `γ` intertwines the two actions of `W`. This is the
compatibility that `TauCeti.Langlands.LGroup.congr` asks for, with the identity of `W`. -/
theorem asIso_hom_comp_eq_of_conj {σ₁ σ₂ : W →* Aut H} {τ : W' →* Aut H} {f₁ f₂ : W →* W'}
    (h₁ : ∀ w, (τ (f₁ w)).asIso.hom ≫ 𝟙 H = 𝟙 H ≫ (σ₁ w).asIso.hom)
    (h₂ : ∀ w, (τ (f₂ w)).asIso.hom ≫ 𝟙 H = 𝟙 H ≫ (σ₂ w).asIso.hom) {γ : W'}
    (hf : ∀ w, f₁ w = γ⁻¹ * f₂ w * γ) (w : W) :
    (σ₁ w).asIso.hom ≫ (τ γ).asIso.hom = (τ γ).asIso.hom ≫ (σ₂ (MulEquiv.refl W w)).asIso.hom := by
  have h₁ := h₁ w
  have h₂ := h₂ w
  rw [Category.comp_id, Category.id_comp] at h₁ h₂
  simp [← h₁, ← h₂, hf, mul_assoc]

/-- **Conjugate homomorphisms of the acting groups.** Let `W'` act on `G`, and let `W` act through
`f₂` and through its conjugate `f₁ = γ⁻¹ f₂ γ` for an element `γ` of `W'`. The action of `γ` on `G`
gives an isomorphism of the two L-groups for `W`. In the L-group for `W'` it becomes conjugation
by `γ`. -/
theorem map_congr_eq_conj {σ₁ σ₂ : W →* Aut H} {τ : W' →* Aut H} {f₁ f₂ : W →* W'}
    (h₁ : ∀ w, (τ (f₁ w)).asIso.hom ≫ 𝟙 H = 𝟙 H ≫ (σ₁ w).asIso.hom)
    (h₂ : ∀ w, (τ (f₂ w)).asIso.hom ≫ 𝟙 H = 𝟙 H ≫ (σ₂ w).asIso.hom) {γ : W'}
    (hf : ∀ w, f₁ w = γ⁻¹ * f₂ w * γ) (x : LGroup σ₁ K) :
    map (𝟙 H) f₂ h₂ K
        (congr (τ γ).asIso (.refl W) (asIso_hom_comp_eq_of_conj h₁ h₂ hf) K x) =
      inr γ * map (𝟙 H) f₁ h₁ K x * (inr γ)⁻¹ := by
  have hγ : pointsAction τ K γ x.left = BialgHom.mapDomain (τ γ).asIso.inv.hom x.left := by
    rw [pointsAction_apply, Aut.inv_asIso, Iso.symm_hom]
  exact SemidirectProduct.ext (by simp [hγ]) (by simp [hf, mul_assoc])

end Congr

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q} {σ : W →* Aut H}
  (h : ρ.comp η = σ) {K : Type u} [CommRing K] [Algebra k K]

/-- **The comparison of the L-group with a finite form.** If the action `σ` of `W` factors as
`ρ ∘ η` through a finite group `Q`, this is the homomorphism `(g, w) ↦ (g, η w)` from `G(K) ⋊ W` to
the `K`-points of the affine group `G ⋊ Q`. -/
def toFiniteForm :
    LGroup σ K →* WithConv ((ConstantGroup.action ρ).coordinateHopfAlgebra →ₐ[k] K) :=
  (ConstantGroup.semidirectPoint ρ K).comp <| SemidirectProduct.map (.id _) η fun w ↦ by
    rw [← h, pointsAction_comp, MonoidHom.id_comp, MonoidHom.comp_id, MonoidHom.comp_apply]

/-- The comparison with a finite form sends `(g, w)` to the point with components `g` and `η w`. -/
theorem toFiniteForm_apply (x : LGroup σ K) :
    toFiniteForm h x = ConstantGroup.semidirectPoint ρ K ⟨x.left, η x.right⟩ := by
  rw [toFiniteForm, MonoidHom.comp_apply]
  exact congrArg _ (SemidirectProduct.ext (SemidirectProduct.map_left ..)
    (SemidirectProduct.map_right ..))

/-- If `W` is itself the finite group `Q`, then the comparison with the finite form `G ⋊ Q` is
`TauCeti.ConstantGroup.semidirectPoint`. -/
theorem toFiniteForm_id (x : LGroup ρ K) :
    toFiniteForm (MonoidHom.comp_id ρ) x = ConstantGroup.semidirectPoint ρ K x := by
  rw [toFiniteForm_apply, MonoidHom.id_apply]

-- The next lemmas are not `@[simp]`: `simp` rewrites the carrier of `coordinateHopfAlgebra` in the
-- type of `toFiniteForm` to a tensor product, so their left sides are not in `simp` normal form.
/-- On `W` the comparison with a finite form sends `w` to the constant point `η w`. -/
theorem toFiniteForm_inr (w : W) :
    toFiniteForm h (inr w : LGroup σ K) = ConstantGroup.semidirectPoint ρ K (inr (η w)) := by
  rw [toFiniteForm_apply, left_inr, right_inr, mk_eq_inl_mul_inr, map_one, one_mul]

/-- An element of the L-group whose `W`-coordinate is trivial in `Q` goes to its
`G(K)`-coordinate. -/
theorem toFiniteForm_of_map_right_eq_one {x : LGroup σ K} (hx : η x.right = 1) :
    toFiniteForm h x =
      BialgHom.mapDomain (ConstantGroup.action ρ).coordinateInl.hom x.left := by
  rw [toFiniteForm_apply, ← ConstantGroup.semidirectPoint_inl]
  exact congrArg _ (SemidirectProduct.ext rfl hx)

/-- On `G(K)` the comparison with a finite form is the inclusion of the normal factor. -/
theorem toFiniteForm_inl (g : WithConv (H →ₐ[k] K)) :
    toFiniteForm h (inl g : LGroup σ K) =
      BialgHom.mapDomain (ConstantGroup.action ρ).coordinateInl.hom g :=
  toFiniteForm_of_map_right_eq_one h (by rw [right_inl, map_one])

/-- The comparison with a finite form is injective on `G(K)`. -/
theorem toFiniteForm_inl_injective :
    Function.Injective fun g ↦ toFiniteForm h (inl g : LGroup σ K) := by
  simp only [toFiniteForm_inl]
  exact BialgHom.mapDomain_injective_of_surjective _
    (ConstantGroup.action ρ).coordinateInl_surjective

/-- The kernel of the comparison with a finite form is the kernel of `W → Q`, embedded by the
section `w ↦ (1, w)`. -/
theorem ker_toFiniteForm [Nontrivial K] :
    (toFiniteForm (K := K) h).ker = η.ker.map inr := by
  rw [toFiniteForm, MonoidHom.ker_comp_of_injective _ _ (ConstantGroup.semidirectPoint_injective ρ),
    ker_map_id_left]

/-- The comparison with a finite form is injective on `G(K)`. -/
theorem disjoint_ker_toFiniteForm_ker_rightHom :
    Disjoint (toFiniteForm (K := K) h).ker (rightHom : LGroup σ K →* W).ker := by
  rw [← range_inl_eq_ker_rightHom, Subgroup.disjoint_def]
  rintro _ hg ⟨g, rfl⟩
  rw [MonoidHom.mem_ker, toFiniteForm_inl] at hg
  rw [(BialgHom.mapDomain_injective_of_surjective _
    (ConstantGroup.action ρ).coordinateInl_surjective).eq_iff' (map_one _) |>.mp hg, map_one]

/-- If the spectrum of `K` is connected or empty and `W → Q` is surjective, then the comparison with
the finite form `G ⋊ Q` is surjective. -/
theorem toFiniteForm_surjective [PreconnectedSpace (PrimeSpectrum K)]
    (hη : Function.Surjective η) : Function.Surjective (toFiniteForm (K := K) h) := fun p ↦ by
  obtain ⟨x, rfl⟩ := ConstantGroup.semidirectPoint_surjective ρ p
  obtain ⟨w, hw⟩ := hη x.right
  exact ⟨⟨x.left, w⟩, by rw [toFiniteForm_apply, hw]⟩

/-- **The image of the comparison with a finite form.** A `K`-point of `G ⋊ Q` comes from the
L-group exactly when its component in `Q`, a locally constant map on `Spec K`, is constant with a
value in the image of `W`. -/
theorem mem_range_toFiniteForm_iff
    {p : WithConv ((ConstantGroup.action ρ).coordinateHopfAlgebra →ₐ[k] K)} :
    p ∈ (toFiniteForm (K := K) h).range ↔ ∃ w, ConstantGroup.pointsEquivLocallyConstant
      (BialgHom.mapDomain (ConstantGroup.action ρ).coordinateRightHom.hom p) =
        .const _ (η w) := by
  rw [← ConstantGroup.semidirectPointsEquivLocallyConstant_right]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.right, by
      rw [toFiniteForm_apply, ConstantGroup.semidirectPointsEquivLocallyConstant_semidirectPoint]⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨(ConstantGroup.semidirectPointsEquivLocallyConstant ρ K p).left, w⟩,
      (toFiniteForm_apply h _).trans
        (ConstantGroup.semidirectPoint_mk_left_of_right_eq_const ρ hw)⟩

/-- A set of elements of the L-group has finite image in a finite form exactly when the set of its
`G(K)`-coordinates is finite. So finiteness of the image does not depend on the finite form. -/
theorem finite_image_toFiniteForm_iff {S : Set (LGroup σ K)} :
    (toFiniteForm h '' S).Finite ↔ (SemidirectProduct.left '' S).Finite := by
  cases subsingleton_or_nontrivial K
  · -- Over the zero ring every group of points is trivial.
    exact iff_of_true (Set.toFinite _) (Set.toFinite _)
  have himage : toFiniteForm h '' S =
      (ConstantGroup.semidirectPoint ρ K ∘ SemidirectProduct.equivProd.symm) ''
        ((fun x : LGroup σ K ↦ (x.left, η x.right)) '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ ↦ (toFiniteForm_apply h x).trans <|
      congrArg _ (SemidirectProduct.ext (by simp) (by simp))
  rw [himage, Set.finite_image_iff ((ConstantGroup.semidirectPoint_injective ρ).comp
      SemidirectProduct.equivProd.symm.injective).injOn, ← Set.finite_image_fst_and_snd_iff,
    and_iff_left (Set.toFinite _), Set.image_image]

/-- The comparison of the L-group with a finite form is continuous if the kernel of `W → Q` is
open. -/
theorem continuous_toFiniteForm [TopologicalSpace W] [SeparatelyContinuousMul W]
    [TopologicalSpace K] [IsTopologicalSemiring K] (hη : IsOpen (η.ker : Set W)) :
    Continuous (toFiniteForm (K := K) h) := by
  have hx (x : LGroup σ K) : toFiniteForm h x =
      BialgHom.mapDomain (ConstantGroup.action ρ).coordinateInl.hom x.left *
        ConstantGroup.semidirectPoint ρ K (inr (η x.right)) := by
    rw [toFiniteForm_apply, ← ConstantGroup.semidirectPoint_inl, ← map_mul, ← mk_eq_inl_mul_inr]
  have hl : Continuous fun x : LGroup σ K ↦
      BialgHom.mapDomain (ConstantGroup.action ρ).coordinateInl.hom x.left :=
    (BialgHom.continuous_mapDomain _).comp continuous_left
  have hr : Continuous fun x : LGroup σ K ↦
      ConstantGroup.semidirectPoint ρ K (inr (η x.right)) :=
    ((η.isLocallyConstant_of_isOpen_ker hη).comp
      fun q ↦ ConstantGroup.semidirectPoint ρ K (inr q)).continuous.comp continuous_right
  exact (hl.mul hr).congr fun x ↦ (hx x).symm

end FiniteForm

section Representation

open TauCeti.Comodule TauCeti.ConstantGroup
open scoped TensorProduct

/-- **The representation of an L-group attached to an algebraic representation.** Let a finite group
`Q` act on `G = Spec H`. An algebraic representation `V` of the affine group `G ⋊ Q` gives a
representation of the group `G(K) ⋊ Q` on `K ⊗ V`. -/
def representation {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) (K : Type u) [CommRing K]
    [Algebra k K] (V : Type*) [AddCommMonoid V] [Module k V]
    [Comodule k (action ρ).coordinateHopfAlgebra V] :
    Representation K (LGroup ρ K) (K ⊗[k] V) :=
  (pointsRepresentation (A := K) V : Representation K _ _).comp (semidirectPoint ρ K)

/-- The definition of `representation`: it is the composite of the representation of the points of
`G ⋊ Q` in `K` with the homomorphism from `G(K) ⋊ Q` to these points. -/
theorem representation_def {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) (K : Type u)
    [CommRing K] [Algebra k K] (V : Type*) [AddCommMonoid V] [Module k V]
    [Comodule k (action ρ).coordinateHopfAlgebra V] :
    representation ρ K V =
      (pointsRepresentation (A := K) V : Representation K _ _).comp (semidirectPoint ρ K) :=
  (rfl)

/-- An element of `G(K) ⋊ Q` acts through the corresponding point of `G ⋊ Q`. -/
@[simp]
theorem representation_apply {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) {K : Type u}
    [CommRing K] [Algebra k K] (V : Type*) [AddCommMonoid V] [Module k V]
    [Comodule k (action ρ).coordinateHopfAlgebra V] (x : LGroup ρ K) :
    representation ρ K V x = pointsRepresentation V (semidirectPoint ρ K x) :=
  (rfl)

/-- On points, `TauCeti.ConstantGroup.mapNormal` is the homomorphism of L-groups given by an
equivariant homomorphism of affine groups. -/
theorem mapDomain_mapNormal_semidirectPoint_eq_map {Q K : Type u} [Group Q] [Finite Q]
    [CommRing K] [Algebra k K] {H' : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H}
    {ρ' : Q →* Aut H'} {φ : H' ⟶ H} (h : ∀ q, (ρ' q).asIso.hom ≫ φ = φ ≫ (ρ q).asIso.hom)
    (x : LGroup ρ K) :
    BialgHom.mapDomain (mapNormal φ h).hom (semidirectPoint ρ K x) =
      semidirectPoint ρ' K (map φ (.id Q) h K x) :=
  (mapDomain_mapNormal_semidirectPoint h x.left x.right).trans <|
    congrArg _ <| SemidirectProduct.ext (by simp) (by simp)

/-- Let `f : G → G'` be a homomorphism that is equivariant along a homomorphism `θ : Q → Q'` of
finite groups. On points, the homomorphism `G ⋊ Q → G' ⋊ Q'` of affine groups given by `f` and `θ`
is the homomorphism of L-groups given by `f` and `θ`. -/
theorem mapDomain_restrictActing_comp_mapNormal_semidirectPoint_eq_map {Q Q' K : Type u} [Group Q]
    [Finite Q] [Group Q'] [Finite Q'] [CommRing K] [Algebra k K] {H' : _root_.CommHopfAlgCat.{u} k}
    {ρ : Q →* Aut H} {ρ' : Q' →* Aut H'} {φ : H' ⟶ H} {θ : Q →* Q'}
    (h : ∀ q, (ρ' (θ q)).asIso.hom ≫ φ = φ ≫ (ρ q).asIso.hom) (x : LGroup ρ K) :
    BialgHom.mapDomain (restrictActing ρ' θ ≫ mapNormal (ρ' := ρ'.comp θ) φ h).hom
      (semidirectPoint ρ K x) = semidirectPoint ρ' K (map φ θ h K x) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  refine (congrArg _ (mapDomain_mapNormal_semidirectPoint (ρ' := ρ'.comp θ) h x.left x.right)).trans
    ((mapDomain_restrictActing_semidirectPoint ρ' θ _ _).trans ?_)
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- **Pullback of representations along a homomorphism of finite forms.** Let `ψ` be a homomorphism
`G ⋊ Q → G' ⋊ Q'` of affine groups, given on coordinate rings, which on the elements of `G(K) ⋊ Q`
is the homomorphism `m` to `G'(K) ⋊ Q'`. Let `V` be an algebraic representation of `G' ⋊ Q'`. The
representation of `G(K) ⋊ Q` given by the pullback of `V` along `ψ` is the composite with `m` of the
representation of `G'(K) ⋊ Q'` given by `V`. -/
theorem representation_corestrict {Q Q' K : Type u} [Group Q] [Finite Q] [Group Q'] [Finite Q']
    [CommRing K] [Algebra k K] {H' : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H}
    {ρ' : Q' →* Aut H'} {ψ : (action ρ').coordinateHopfAlgebra ⟶ (action ρ).coordinateHopfAlgebra}
    {m : LGroup ρ K →* LGroup ρ' K}
    (h : ∀ x, BialgHom.mapDomain ψ.hom (semidirectPoint ρ K x) = semidirectPoint ρ' K (m x))
    (V : Type*) [AddCommMonoid V] [Module k V] [Comodule k (action ρ').coordinateHopfAlgebra V] :
    letI := Comodule.Corestrict (M := V) ψ.hom.toCoalgHom
    representation ρ K V = (representation ρ' K V).comp m := by
  let := Comodule.Corestrict (M := V) ψ.hom.toCoalgHom
  ext1 x
  rw [MonoidHom.comp_apply, representation_apply, representation_apply, ← h,
    pointsRepresentation_apply, pointsRepresentation_apply, BialgHom.mapDomain_apply, ofConv_toConv]
  exact Comodule.endOfPoint_corestrict (V := V) ψ.hom (semidirectPoint ρ K x).ofConv

/-- **Pullback of representations along an equivariant homomorphism.** Let `f : G → G'` be a
`Q`-equivariant homomorphism, and let `V` be an algebraic representation of `G' ⋊ Q`. The
representation of `G(K) ⋊ Q` given by the pullback of `V` to `G ⋊ Q` is the composite of that of
`G'(K) ⋊ Q` with the homomorphism of L-groups given by `f`. -/
theorem representation_corestrict_mapNormal {Q K : Type u} [Group Q] [Finite Q] [CommRing K]
    [Algebra k K] {H' : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} {ρ' : Q →* Aut H'}
    {φ : H' ⟶ H} (h : ∀ q, (ρ' q).asIso.hom ≫ φ = φ ≫ (ρ q).asIso.hom) (V : Type*)
    [AddCommMonoid V] [Module k V] [Comodule k (action ρ').coordinateHopfAlgebra V] :
    letI := Comodule.Corestrict (M := V) (mapNormal φ h).hom.toCoalgHom
    representation ρ K V = (representation ρ' K V).comp (map φ (.id Q) h K) :=
  representation_corestrict (mapDomain_mapNormal_semidirectPoint_eq_map h) V

end Representation

end LGroup

end TauCeti.Langlands
