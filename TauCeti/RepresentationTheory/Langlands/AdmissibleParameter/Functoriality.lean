/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Tempered
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Maps.Proper.CompactClosure
import TauCeti.Topology.Separation.Hausdorff

/-!
# Functoriality of admissible parameters

Let a group `W` act on affine groups `G = Spec H` and `G' = Spec H'` over a perfect field `k`,
through finite groups of automorphisms, and assume that the order of the group through which it acts
on `G'` is nonzero in `k`. Let `G → G'` be a `W`-equivariant homomorphism. It induces a homomorphism
of L-groups `G(k) ⋊ W → G'(k) ⋊ W` over `W`. The composite of an admissible parameter of `G` with
this homomorphism is an admissible parameter of `G'`, and this construction descends to conjugacy
classes. No condition on the order of the group acting on `G` is needed, because the existence of a
parameter of `G` implies that the elements of this group have orders nonzero in `k`.

If `G` is a closed subgroup of `G'` and `k` is also infinite, then the parameters of `G'` that arise
are those with values in the L-group of `G`.

## Main definitions

* `TauCeti.Langlands.AdmissibleParameter.map`: the composite of an admissible parameter with the
  homomorphism of L-groups.
* `TauCeti.Langlands.AdmissibleParameterClass.map`: the induced map on conjugacy classes.

## Main results

* `TauCeti.Langlands.AdmissibleParameter.mem_range_map_iff_of_surjective`: for a closed immersion,
  the image consists of the parameters with values in the closed subgroup.
* `TauCeti.Langlands.AdmissibleParameter.IsTempered.map`: temperedness is preserved.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [PerfectField k] [TopologicalSpace k]
  {H H' : _root_.CommHopfAlgCat.{u} k} {W : Type v} [Group W] [TopologicalSpace W]
  {σ : W →* Aut H} [Finite σ.range]
  {σ' : W →* Aut H'} [Finite σ'.range] [NeZero (Nat.card σ'.range : k)] {I : Subgroup W}
  {φ : H' ⟶ H} (h : ∀ w, (σ' w).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

namespace AdmissibleParameter

/-- **Functoriality of admissible parameters.** The composite of an admissible parameter of `G` with
the homomorphism of L-groups induced by an equivariant homomorphism `G → G'`, given by `φ` on
coordinate rings. The order of the finite group through which `W` acts on `G'` is assumed to be
nonzero in `k`, so that semisimple elements are preserved. -/
def map (ρ : AdmissibleParameter σ I) : AdmissibleParameter σ' I where
  toMonoidHom := (LGroup.map φ (.id W) h k).comp ρ.toMonoidHom
  rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp
  continuous_toMonoidHom :=
    (LGroup.continuous_map φ (.id W) h k continuous_id).comp ρ.continuous_toMonoidHom
  finite_image_left := by
    simpa [Set.image_image, -BialgHom.mapDomain_apply] using
      ρ.finite_image_left.image (BialgHom.mapDomain φ.hom)
  isSemisimple_toMonoidHom w := (ρ.isSemisimple_toMonoidHom w).map (f := .id W) h
    (σ'.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))
  isAlgebraic_comp_inr := by
    rw [MonoidHom.comp_assoc]
    exact ρ.isAlgebraic_comp_inr.map (f := .id W) h

@[simp]
theorem map_apply (ρ : AdmissibleParameter σ I) (x : W × SL(2, k)) :
    ρ.map h x = LGroup.map φ (.id W) h k (ρ x) :=
  (rfl)

@[simp]
theorem toMonoidHom_map (ρ : AdmissibleParameter σ I) :
    (ρ.map h).toMonoidHom = (LGroup.map φ (.id W) h k).comp ρ.toMonoidHom :=
  (rfl)

/-- The restriction to `W` of the composite is the composite of the restriction to `W`. -/
@[simp]
theorem weil_map (ρ : AdmissibleParameter σ I) :
    (ρ.map h).weil = (LGroup.map φ (.id W) h k).comp ρ.weil :=
  MonoidHom.ext fun w ↦ by simp

/-- Functoriality takes the parameter given by a section `f` of the L-group to the parameter given
by the composite of `f` with the homomorphism of L-groups. -/
@[simp]
theorem map_ofWeil (f : W →* LGroup σ k) (hf : rightHom.comp f = MonoidHom.id W)
    (hc : Continuous f) (hI : ((fun w ↦ (f w).left) '' (I : Set W)).Finite)
    (hs : ∀ w, LGroup.IsSemisimple (f w)) :
    (ofWeil f hf hc hI hs).map h = ofWeil ((LGroup.map φ (.id W) h k).comp f)
      (by simpa using ((ofWeil f hf hc hI hs).map h).rightHom_comp_weil)
      (by simpa using ((ofWeil f hf hc hI hs).map h).continuous_weil)
      (by simpa [-BialgHom.mapDomain_apply] using ((ofWeil f hf hc hI hs).map h).finite_image_left)
      (fun w ↦ by simpa using ((ofWeil f hf hc hI hs).map h).isSemisimple_weil w) :=
  ext fun x ↦ by simp

/-- Functoriality takes the standard parameter to the standard parameter. -/
@[simp]
theorem map_standard [NeZero (Nat.card σ.range : k)] :
    (standard σ I).map h = standard σ' I :=
  ext fun x ↦ by simp

/-- The identity of `G` induces the identity on admissible parameters. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : k)] (ρ : AdmissibleParameter σ I) :
    ρ.map (φ := 𝟙 H) (fun _ ↦ by simp) = ρ :=
  ext fun x ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} k} {σ'' : W →* Aut H''} [Finite σ''.range]
    [NeZero (Nat.card σ''.range : k)] {φ' : H'' ⟶ H'}
    (h' : ∀ w, (σ'' w).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom) (ρ : AdmissibleParameter σ I) :
    (ρ.map h).map h' = ρ.map (φ := φ' ≫ φ) (fun w ↦ by simp [reassoc_of% (h' w), h w]) :=
  ext fun x ↦ by simpa using DFunLike.congr_fun (LGroup.map_comp_map φ (.id W) h k φ' (.id W) h') _

/-- If `G(k) → G'(k)` is injective, for example for a closed immersion `G → G'`, then an admissible
parameter of `G` is determined by its image. -/
theorem map_injective (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom)) :
    Function.Injective (map (I := I) h) := fun ρ ρ' hρ ↦
  ext fun x ↦ LGroup.map_injective φ (.id W) h k hφ Function.injective_id <| by
    simpa using DFunLike.congr_fun hρ x

/-- **Parameters with values in a closed subgroup.** Let `G` be a closed subgroup of `G'`, stable
under `W`, over an infinite perfect field. An admissible parameter of `G'` comes from one of `G`
if and only if its `G'(k)`-coordinates lie in `G(k)`. -/
theorem mem_range_map_iff_of_surjective [Infinite k] (hφ : Function.Surjective φ.hom)
    {ρ' : AdmissibleParameter σ' I} :
    ρ' ∈ Set.range (map (I := I) h) ↔
      ∀ x, (ρ' x).left ∈ (BialgHom.mapDomain (A := k) φ.hom).range := by
  refine ⟨?_, fun hρ' ↦ ?_⟩
  · rintro ⟨ρ, rfl⟩ x
    exact ⟨(ρ x).left, by simp⟩
  · have hinj := BialgHom.mapDomain_injective_of_surjective (A := k) φ.hom hφ
    obtain ⟨θ, hθ, hcont, halg⟩ := LGroup.exists_continuous_map_comp_eq_of_surjective h hφ
      (ρ := ρ'.toMonoidHom) ρ'.continuous_toMonoidHom (by simpa using hρ')
    have hθ' (x : W × SL(2, k)) : LGroup.map φ (.id W) h k (θ x) = ρ' x := by
      simpa using DFunLike.congr_fun hθ x
    have hr (x : W × SL(2, k)) : (θ x).right = x.1 := by
      simpa using congrArg SemidirectProduct.right (hθ' x)
    have hss (w : W) : LGroup.IsSemisimple (LGroup.map φ (.id W) h k (θ (w, 1))) := by
      simpa [hθ'] using ρ'.isSemisimple_weil w
    have hfin : ((fun w ↦ (θ (w, 1)).left) '' (I : Set W)).Finite := by
      refine Set.Finite.of_finite_image (f := BialgHom.mapDomain (A := k) φ.hom) ?_ hinj.injOn
      simpa [Set.image_image, ← hθ', -BialgHom.mapDomain_apply] using ρ'.finite_image_left
    have hss' (w : W) : LGroup.IsSemisimple (θ (w, 1)) :=
      (LGroup.isSemisimple_map_iff_of_surjective (f := .id W) h hφ
        (σ'.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))).mp (hss w)
    have halg' := (halg (.inr W SL(2, k))).mpr ρ'.isAlgebraic_comp_inr
    -- The coercion of the constructed parameter to functions is `θ` by definition.
    exact ⟨⟨θ, MonoidHom.ext fun x ↦ by simp [hr], hcont, hfin, hss', halg'⟩, ext hθ'⟩

/-- **Functoriality preserves tempered parameters.** -/
theorem IsTempered.map [R1Space k] {ρ : AdmissibleParameter σ I} (hρ : ρ.IsTempered) :
    (ρ.map h).IsTempered := by
  rw [isTempered_iff] at hρ ⊢
  simpa [Function.comp_def, -BialgHom.mapDomain_apply] using
    IsCompact.closure_range_comp hρ (BialgHom.continuous_mapDomain φ.hom)

/-- If `G(k) → G'(k)` is proper, then an admissible parameter of `G` is tempered exactly when its
image is. This covers isomorphisms, and closed immersions `G → G'` over a T1 field by
`BialgHom.isClosedEmbedding_mapDomain_of_surjective`. -/
theorem isTempered_map_iff (hp : IsProperMap (BialgHom.mapDomain (A := k) φ.hom))
    {ρ : AdmissibleParameter σ I} :
    (ρ.map h).IsTempered ↔ ρ.IsTempered := by
  rw [isTempered_iff, isTempered_iff, ← hp.isCompact_closure_image_iff, ← Set.range_comp]
  simp [Function.comp_def, -BialgHom.mapDomain_apply]

section Conj

variable [SeparatelyContinuousMul (LGroup σ k)] [SeparatelyContinuousMul (LGroup σ' k)]

/-- Functoriality commutes with conjugation. -/
@[simp]
theorem map_smul (x : (rightHom : LGroup σ k →* W).ker) (ρ : AdmissibleParameter σ I) :
    (x • ρ).map h = LGroup.mapKer φ (.id W) h k x • ρ.map h :=
  ext fun y ↦ by simp

end Conj

end AdmissibleParameter

namespace AdmissibleParameterClass

variable [SeparatelyContinuousMul (LGroup σ k)] [SeparatelyContinuousMul (LGroup σ' k)]

/-- **Functoriality on conjugacy classes**: the map from conjugacy classes of admissible parameters
of `G` to those of `G'` induced by an equivariant homomorphism `G → G'`. -/
def map : AdmissibleParameterClass σ I → AdmissibleParameterClass σ' I :=
  MulActionHom.orbitRelQuotientMap (σ := LGroup.mapKer φ (.id W) h k)
    ⟨AdmissibleParameter.map h, fun x ρ ↦ ρ.map_smul h x⟩

@[simp]
theorem map_mk (ρ : AdmissibleParameter σ I) :
    map h (Quotient.mk _ ρ) = Quotient.mk _ (ρ.map h) :=
  MulActionHom.orbitRelQuotientMap_mk _ ρ

/-- The identity of `G` induces the identity on conjugacy classes. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : k)] (c : AdmissibleParameterClass σ I) :
    c.map (φ := 𝟙 H) (fun _ ↦ by simp) = c := by
  induction c using Quotient.inductionOn with
  | h ρ => simp

/-- The map on conjugacy classes induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} k} {σ'' : W →* Aut H''} [Finite σ''.range]
    [NeZero (Nat.card σ''.range : k)] [SeparatelyContinuousMul (LGroup σ'' k)] {φ' : H'' ⟶ H'}
    (h' : ∀ w, (σ'' w).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom) (c : AdmissibleParameterClass σ I) :
    (c.map h).map h' = c.map (φ := φ' ≫ φ) (fun w ↦ by simp [reassoc_of% (h' w), h w]) := by
  induction c using Quotient.inductionOn with
  | h ρ => simp

/-- Functoriality preserves tempered conjugacy classes. -/
theorem IsTempered.map [R1Space k] {c : AdmissibleParameterClass σ I} (hc : c.IsTempered) :
    (c.map h).IsTempered := by
  induction c using Quotient.inductionOn with
  | h ρ => simpa using ((isTempered_mk ρ).mp hc).map h

/-- If `G(k) → G'(k)` is proper, then a class of admissible parameters of `G` is tempered exactly
when its image is. -/
theorem isTempered_map_iff (hp : IsProperMap (BialgHom.mapDomain (A := k) φ.hom))
    {c : AdmissibleParameterClass σ I} : (c.map h).IsTempered ↔ c.IsTempered := by
  induction c using Quotient.inductionOn with
  | h ρ =>
    rw [map_mk, isTempered_mk, isTempered_mk, AdmissibleParameter.isTempered_map_iff h hp]

end AdmissibleParameterClass

end TauCeti.Langlands
