/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Functoriality
public import TauCeti.RepresentationTheory.Langlands.Arthur.Parameter.Class
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Functoriality of Arthur parameters

Let a group `W` act on affine groups `G = Spec H` and `G' = Spec H'` over a perfect field `k`,
through finite groups of automorphisms, and assume that the order of the group through which it acts
on `G'` is nonzero in `k`. Let `G → G'` be a `W`-equivariant homomorphism. The composite of an
Arthur parameter `ψ` of `G` with the induced homomorphism of L-groups `f : G(k) ⋊ W → G'(k) ⋊ W` is
an Arthur parameter of `G'`. This construction is compatible with conjugation, with the restrictions
to the two factors, with boundedness, with triviality on either `SL₂`, and with the associated
Langlands parameters: `φ_{f ∘ ψ} = f ∘ φ_ψ`.

If `G` is a closed subgroup of `G'` and `k` is also infinite, then the Arthur parameters of `G'`
that arise are those with values in the L-group of `G`.

## Main definitions

* `TauCeti.Langlands.ArthurParameter.map`: the composite of an Arthur parameter with the
  homomorphism of L-groups.
* `TauCeti.Langlands.ArthurParameterClass.map`: the induced map on conjugacy classes.

## Main results

* `TauCeti.Langlands.ArthurParameter.admissibleParameter_map`: the associated Langlands parameter of
  the composite is the composite of the associated Langlands parameter.
* `TauCeti.Langlands.ArthurParameter.mem_range_map_iff_of_surjective`: for a closed immersion, the
  image consists of the parameters with values in the closed subgroup.

## References

* J. Arthur, *The endoscopic classification of representations*, §1.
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

namespace ArthurParameter

/-- **Functoriality of Arthur parameters.** The composite of an Arthur parameter of `G` with the
homomorphism of L-groups induced by an equivariant homomorphism `G → G'`, given by `φ` on coordinate
rings. The order of the finite group through which `W` acts on `G'` is assumed to be nonzero in `k`,
so that semisimple elements are preserved. -/
def map (ψ : ArthurParameter σ I) : ArthurParameter σ' I where
  toMonoidHom := (LGroup.map φ (.id W) h k).comp ψ.toMonoidHom
  rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp
  continuous_toMonoidHom :=
    (LGroup.continuous_map φ (.id W) h k continuous_id).comp ψ.continuous_toMonoidHom
  finite_image_left := by
    simpa [-BialgHom.mapDomain_apply] using (ψ.restrict.map h).finite_image_left
  isSemisimple_toMonoidHom w := by simpa using (ψ.restrict.map h).isSemisimple_toMonoidHom w
  isAlgebraic_comp_inl_comp_inr := by
    rw [MonoidHom.comp_assoc]
    exact ψ.isAlgebraic_comp_inl_comp_inr.map (f := .id W) h
  isAlgebraic_comp_inr := by
    rw [MonoidHom.comp_assoc]
    exact ψ.isAlgebraic_comp_inr.map (f := .id W) h

@[simp]
theorem map_apply (ψ : ArthurParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    ψ.map h x = LGroup.map φ (.id W) h k (ψ x) :=
  (rfl)

@[simp]
theorem toMonoidHom_map (ψ : ArthurParameter σ I) :
    (ψ.map h).toMonoidHom = (LGroup.map φ (.id W) h k).comp ψ.toMonoidHom :=
  (rfl)

@[simp]
theorem restrict_map (ψ : ArthurParameter σ I) : (ψ.map h).restrict = ψ.restrict.map h :=
  AdmissibleParameter.ext fun x ↦ by simp

@[simp]
theorem arthurSL2_map (ψ : ArthurParameter σ I) :
    (ψ.map h).arthurSL2 = (LGroup.map φ (.id W) h k).comp ψ.arthurSL2 :=
  MonoidHom.ext fun s ↦ by simp

/-- **The associated Langlands parameter of `f ∘ ψ` is `f ∘ φ_ψ`**, for the homomorphism `f` of
L-groups induced by `G → G'`. -/
@[simp]
theorem admissibleParameter_map (ψ : ArthurParameter σ I) (χ : W →ₜ* kˣ)
    (hχ : (χ '' (I : Set W)).Finite) :
    (ψ.map h).admissibleParameter χ hχ = (ψ.admissibleParameter χ hχ).map h :=
  AdmissibleParameter.ext fun x ↦ by simp

/-- The extension of admissible parameters to Arthur parameters is functorial. -/
@[simp]
theorem _root_.TauCeti.Langlands.AdmissibleParameter.toArthurParameter_map
    (ρ : AdmissibleParameter σ I) : (ρ.map h).toArthurParameter = ρ.toArthurParameter.map h :=
  ext fun x ↦ by simp

/-- Functoriality of the Arthur parameter `(x, s) ↦ ρ x * θ s` is functoriality of `ρ` and `θ`. -/
@[simp]
theorem _root_.TauCeti.Langlands.AdmissibleParameter.map_coprodSL2 [IsTopologicalRing k]
    (ρ : AdmissibleParameter σ I) (θ : SL(2, k) →* LGroup σ k)
    (hθ : LGroup.IsAlgebraic θ) (hc : ∀ x s, Commute (ρ x) (θ s)) :
    (ρ.coprodSL2 θ hθ hc).map h =
      (ρ.map h).coprodSL2 ((LGroup.map φ (.id W) h k).comp θ) (hθ.map (f := .id W) h)
        fun x s ↦ by simpa using (hc x s).map (LGroup.map φ (.id W) h k) :=
  ext_restrict (by simp) (by simp)

/-- The identity of `G` induces the identity on Arthur parameters. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : k)] (ψ : ArthurParameter σ I) :
    ψ.map (φ := 𝟙 H) (fun _ ↦ by simp) = ψ :=
  ext fun x ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} k} {σ'' : W →* Aut H''} [Finite σ''.range]
    [NeZero (Nat.card σ''.range : k)] {φ' : H'' ⟶ H'}
    (h' : ∀ w, (σ'' w).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom) (ψ : ArthurParameter σ I) :
    (ψ.map h).map h' = ψ.map (φ := φ' ≫ φ) (fun w ↦ by simp [reassoc_of% (h' w), h w]) :=
  ext fun x ↦ by simpa using DFunLike.congr_fun (LGroup.map_comp_map φ (.id W) h k φ' (.id W) h') _

/-- If `G(k) → G'(k)` is injective, for example for a closed immersion `G → G'`, then an Arthur
parameter of `G` is determined by its image. -/
theorem map_injective (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom)) :
    Function.Injective (map (I := I) h) := fun ψ ψ' hψ ↦
  ext fun x ↦ LGroup.map_injective φ (.id W) h k hφ Function.injective_id <| by
    simpa using DFunLike.congr_fun hψ x

/-- **Arthur parameters with values in a closed subgroup.** Let `G` be a closed subgroup of `G'`,
stable under `W`, over an infinite perfect field. An Arthur parameter of `G'` comes from one of
`G` if and only if its `G'(k)`-coordinates lie in `G(k)`. -/
theorem mem_range_map_iff_of_surjective [Infinite k] (hφ : Function.Surjective φ.hom)
    {ψ' : ArthurParameter σ' I} :
    ψ' ∈ Set.range (map (I := I) h) ↔
      ∀ x, (ψ' x).left ∈ (BialgHom.mapDomain (A := k) φ.hom).range := by
  refine ⟨?_, fun hψ' ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x
    exact ⟨(ψ x).left, by simp⟩
  · have hφ' := BialgHom.mapDomain_injective_of_surjective (A := k) φ.hom hφ
    have hinj := LGroup.map_injective φ (.id W) h k hφ' Function.injective_id
    obtain ⟨θ, hθ, hcont, halg⟩ := LGroup.exists_continuous_map_comp_eq_of_surjective h hφ
      (ρ := ψ'.toMonoidHom) ψ'.continuous_toMonoidHom (by simpa using hψ')
    have hθ' (x : (W × SL(2, k)) × SL(2, k)) : LGroup.map φ (.id W) h k (θ x) = ψ' x := by
      simpa using DFunLike.congr_fun hθ x
    have hr (x : (W × SL(2, k)) × SL(2, k)) : (θ x).right = x.1.1 := by
      simpa using congrArg SemidirectProduct.right (hθ' x)
    -- The restriction of `θ` to `W × SL₂(k)` is an admissible parameter `ρ`.
    obtain ⟨ρ, hρ⟩ := (AdmissibleParameter.mem_range_map_iff_of_surjective h hφ
      (ρ' := ψ'.restrict)).mpr fun x ↦ by simpa using hψ' (x, 1)
    have hρθ : θ.comp (MonoidHom.inl _ _) = ρ.toMonoidHom := MonoidHom.ext fun x ↦ hinj <| by
      simpa [hθ'] using (DFunLike.congr_fun hρ x).symm
    have hρθ' (x : W × SL(2, k)) : θ (x, 1) = ρ x := by
      simpa using DFunLike.congr_fun hρθ x
    -- The coercion of the constructed parameter to functions is `θ` by definition.
    exact ⟨{
      toMonoidHom := θ
      rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp [hr]
      continuous_toMonoidHom := hcont
      finite_image_left := by simpa [hρθ'] using ρ.finite_image_left
      isSemisimple_toMonoidHom := fun w ↦ by
        simpa [hρθ'] using ρ.isSemisimple_weil w
      isAlgebraic_comp_inl_comp_inr := by
        rw [← MonoidHom.comp_assoc, hρθ]
        exact ρ.isAlgebraic_comp_inr
      isAlgebraic_comp_inr :=
        (halg (.inr (W × SL(2, k)) SL(2, k))).mpr ψ'.isAlgebraic_comp_inr }, ext hθ'⟩

/-- Functoriality preserves bounded Arthur parameters. -/
theorem IsBounded.map [R1Space k] {ψ : ArthurParameter σ I} (hψ : ψ.IsBounded) :
    (ψ.map h).IsBounded := by
  rw [← isTempered_restrict_iff, restrict_map]
  exact (isTempered_restrict_iff.mpr hψ).map h

/-- If `G(k) → G'(k)` is proper, then an Arthur parameter of `G` is bounded exactly when its image
is. This covers isomorphisms, and closed immersions `G → G'` over a T1 field by
`BialgHom.isClosedEmbedding_mapDomain_of_surjective`. -/
theorem isBounded_map_iff (hp : IsProperMap (BialgHom.mapDomain (A := k) φ.hom))
    {ψ : ArthurParameter σ I} :
    (ψ.map h).IsBounded ↔ ψ.IsBounded := by
  rw [← isTempered_restrict_iff, restrict_map, AdmissibleParameter.isTempered_map_iff h hp,
    isTempered_restrict_iff]

/-- Functoriality commutes with conjugation. -/
@[simp]
theorem map_smul [SeparatelyContinuousMul (LGroup σ k)] [SeparatelyContinuousMul (LGroup σ' k)]
    (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I) :
    (x • ψ).map h = LGroup.mapKer φ (.id W) h k x • ψ.map h :=
  ext fun y ↦ by simp

end ArthurParameter

/-! ### Conjugacy classes -/

variable [SeparatelyContinuousMul (LGroup σ k)] [SeparatelyContinuousMul (LGroup σ' k)]

namespace ArthurParameterClass

/-- **Functoriality on conjugacy classes**: the map from conjugacy classes of Arthur parameters of
`G` to those of `G'` induced by an equivariant homomorphism `G → G'`. -/
def map : ArthurParameterClass σ I → ArthurParameterClass σ' I :=
  MulActionHom.orbitRelQuotientMap (σ := LGroup.mapKer φ (.id W) h k)
    ⟨ArthurParameter.map h, fun x ψ ↦ ψ.map_smul h x⟩

@[simp]
theorem map_mk (ψ : ArthurParameter σ I) :
    map h (Quotient.mk _ ψ) = Quotient.mk _ (ψ.map h) :=
  MulActionHom.orbitRelQuotientMap_mk _ ψ

/-- The identity of `G` induces the identity on conjugacy classes. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : k)] (c : ArthurParameterClass σ I) :
    c.map (φ := 𝟙 H) (fun _ ↦ by simp) = c := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

/-- The map on conjugacy classes induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} k} {σ'' : W →* Aut H''} [Finite σ''.range]
    [NeZero (Nat.card σ''.range : k)] [SeparatelyContinuousMul (LGroup σ'' k)] {φ' : H'' ⟶ H'}
    (h' : ∀ w, (σ'' w).asIso.hom ≫ φ' = φ' ≫ (σ' w).asIso.hom) (c : ArthurParameterClass σ I) :
    (c.map h).map h' = c.map (φ := φ' ≫ φ) (fun w ↦ by simp [reassoc_of% (h' w), h w]) := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

/-- The class of the associated Langlands parameter is functorial. -/
@[simp]
theorem admissibleClass_map (χ : W →ₜ* kˣ) (hχ : (χ '' (I : Set W)).Finite)
    (c : ArthurParameterClass σ I) :
    (c.map h).admissibleClass χ hχ = (c.admissibleClass χ hχ).map h := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

/-- Functoriality preserves bounded conjugacy classes. -/
theorem IsBounded.map [R1Space k] {c : ArthurParameterClass σ I} (hc : c.IsBounded) :
    (c.map h).IsBounded := by
  induction c using Quotient.inductionOn with
  | h ψ => simpa using ((isBounded_mk ψ).mp hc).map h

/-- If `G(k) → G'(k)` is proper, then a class of Arthur parameters of `G` is bounded exactly when
its image is. -/
theorem isBounded_map_iff (hp : IsProperMap (BialgHom.mapDomain (A := k) φ.hom))
    {c : ArthurParameterClass σ I} : (c.map h).IsBounded ↔ c.IsBounded := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [map_mk, isBounded_mk, isBounded_mk, ArthurParameter.isBounded_map_iff h hp]

/-- Functoriality preserves triviality on the Arthur `SL₂`. -/
theorem IsTrivialOnArthurSL2.map {c : ArthurParameterClass σ I} (hc : c.IsTrivialOnArthurSL2) :
    (c.map h).IsTrivialOnArthurSL2 := by
  induction c using Quotient.inductionOn with
  | h ψ => simp [(isTrivialOnArthurSL2_mk ψ).mp hc]

/-- If `G(k) → G'(k)` is injective, then a class of Arthur parameters of `G` is trivial on the
Arthur `SL₂` exactly when its image is. -/
theorem isTrivialOnArthurSL2_map_iff
    (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom))
    {c : ArthurParameterClass σ I} :
    (c.map h).IsTrivialOnArthurSL2 ↔ c.IsTrivialOnArthurSL2 := by
  refine ⟨fun hc ↦ ?_, .map h⟩
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [map_mk, isTrivialOnArthurSL2_mk, ArthurParameter.arthurSL2_map] at hc
    exact (isTrivialOnArthurSL2_mk ψ).mpr <| (MonoidHom.cancel_left
      (LGroup.map_injective φ (.id W) h k hφ Function.injective_id)).mp (by simpa using hc)

/-- Functoriality preserves triviality on the Deligne `SL₂`. -/
theorem IsTrivialOnDeligneSL2.map {c : ArthurParameterClass σ I} (hc : c.IsTrivialOnDeligneSL2) :
    (c.map h).IsTrivialOnDeligneSL2 := by
  induction c using Quotient.inductionOn with
  | h ψ => simp [(isTrivialOnDeligneSL2_mk ψ).mp hc]

/-- If `G(k) → G'(k)` is injective, then a class of Arthur parameters of `G` is trivial on the
Deligne `SL₂` exactly when its image is. -/
theorem isTrivialOnDeligneSL2_map_iff
    (hφ : Function.Injective (BialgHom.mapDomain (A := k) φ.hom))
    {c : ArthurParameterClass σ I} :
    (c.map h).IsTrivialOnDeligneSL2 ↔ c.IsTrivialOnDeligneSL2 := by
  refine ⟨fun hc ↦ ?_, .map h⟩
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [map_mk, isTrivialOnDeligneSL2_mk] at hc
    exact (isTrivialOnDeligneSL2_mk ψ).mpr fun s ↦
      LGroup.map_injective φ (.id W) h k hφ Function.injective_id <| by
        rw [← ArthurParameter.map_apply, hc s, map_one]

end ArthurParameterClass

/-- The map from classes of admissible parameters to classes of Arthur parameters is functorial. -/
@[simp]
theorem AdmissibleParameterClass.arthurClass_map (c : AdmissibleParameterClass σ I) :
    arthurClass (c.map h) = (arthurClass c).map h := by
  induction c using Quotient.inductionOn with
  | h ρ => simp

end TauCeti.Langlands
