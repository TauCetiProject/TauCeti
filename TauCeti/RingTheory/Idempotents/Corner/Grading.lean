/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.Algebra.Module.Projective

/-!
# Grading a corner at a homogeneous idempotent

The corner `eAe` of a degree-zero idempotent in a graded algebra inherits the ambient grading.
Its homogeneous components are the ambient components of its elements. Centrality is needed
only to make compression an algebra map; in that case compression is a graded surjection.

This construction lets homogeneous central idempotents split a graded algebra into graded
blocks, while keeping each block's unit equal to its defining idempotent.

A graded algebra map `f : A → B` read in the corner of `B` at `1` (`GradedAlgHom.toCornerOne`)
preserves degrees; induction along it is extension of scalars along `f`.
-/

public section

noncomputable section

namespace TauCeti

variable {R A ι : Type*} [Semiring R] [NonUnitalSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

variable [AddZeroClass ι] {𝒜 : ι → Submodule R A} [SetLike.GradedMul 𝒜] in
/-- Compression by two degree-zero idempotents maps each piece onto its restriction
to the corner, even when the pieces do not form a direct sum. -/
theorem map_codRestrict_mulLeftRight_piece {e f : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (he₀ : e ∈ 𝒜 0) (hf₀ : f ∈ 𝒜 0) (d : ι) :
    (𝒜 d).map (isProj_mulLeftRight_cornerSubmodule R he hf).codRestrict =
      (𝒜 d).comap (cornerSubmodule R e f).subtype := by
  ext x
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.IsProj.codRestrict_apply, LinearMap.mulLeftRight_apply]
    simpa only [zero_add, add_zero] using
      SetLike.mul_mem_graded (SetLike.mul_mem_graded he₀ hy) hf₀
  · exact fun hx ↦ ⟨x, hx, LinearMap.IsProj.codRestrict_apply_cod _ _⟩

variable [AddZeroClass ι] [DecidableEq ι] {𝒜 : ι → Submodule R A}
  [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]

/-- The corner cut out by two degree-zero elements is a homogeneous submodule. -/
theorem isHomogeneous_cornerSubmodule {a b : A} (ha₀ : a ∈ 𝒜 0) (hb₀ : b ∈ 𝒜 0) :
    DirectSum.SetLike.IsHomogeneous 𝒜 (cornerSubmodule R a b) := by
  rw [cornerSubmodule_def]
  rintro d _ ⟨x, rfl⟩
  refine ⟨DirectSum.decompose 𝒜 x d, DirectSum.map_decompose_restrict 𝒜 𝒜
    (LinearMap.mulLeftRight R (a, b)) ?_ d x⟩
  intro j z hz
  simpa only [LinearMap.mulLeftRight_apply, zero_add, add_zero] using
    SetLike.mul_mem_graded (SetLike.mul_mem_graded ha₀ hz) hb₀

variable {a b : A} (ha₀ : a ∈ 𝒜 0) (hb₀ : b ∈ 𝒜 0)

include ha₀ hb₀

/-- The ambient degrees restricted to a corner form an internal direct sum. -/
theorem isInternal_comap_cornerSubmodule :
    DirectSum.IsInternal (fun d ↦ (𝒜 d).comap (cornerSubmodule R a b).subtype) :=
  DirectSum.isInternal_comap 𝒜 _ (cornerSubmodule R a b).subtype Subtype.val_injective
    (fun _ _ ↦ Iff.rfl) fun d x ↦
      ⟨⟨_, isHomogeneous_cornerSubmodule ha₀ hb₀ d x.property⟩, rfl⟩

/-- The grading inherited by the corner `aAb` from two degree-zero elements. -/
def cornerSubmoduleGrading : InternalGrading R (cornerSubmodule R a b) ι where
  piece d := (𝒜 d).comap (cornerSubmodule R a b).subtype
  isInternal := isInternal_comap_cornerSubmodule ha₀ hb₀

/-- Each corner degree is the restriction of the corresponding ambient degree. -/
@[simp]
theorem cornerSubmoduleGrading_piece (d : ι) :
    (cornerSubmoduleGrading ha₀ hb₀).piece d =
      (𝒜 d).comap (cornerSubmodule R a b).subtype := (rfl)

/-- If the corner is projective, so is each ambient degree restricted to it. -/
theorem projective_comap_cornerSubmodule [Module.Projective R (cornerSubmodule R a b)] (d : ι) :
    Module.Projective R ((𝒜 d).comap (cornerSubmodule R a b).subtype) := by
  rw [← cornerSubmoduleGrading_piece ha₀ hb₀]
  exact Module.Projective.directSum_iff.mp
    (Module.Projective.of_equiv' (DirectSum.decomposeLinearEquiv
      (cornerSubmoduleGrading ha₀ hb₀).piece)) d

end TauCeti

namespace IsIdempotentElem

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {e : A} (he : IsIdempotentElem e)

/-- The degree-`i` piece of the corner is its intersection with the ambient degree-`i` piece. -/
def grading (𝒜 : ι → Submodule R A) (i : ι) : Submodule R he.Corner where
  carrier := {x | x.val ∈ 𝒜 i}
  zero_mem' := (𝒜 i).zero_mem
  add_mem' := (𝒜 i).add_mem
  smul_mem' c _ hx := (𝒜 i).smul_mem c hx

@[simp]
theorem mem_grading_iff (𝒜 : ι → Submodule R A) (i : ι) (x : he.Corner) :
    x ∈ he.grading 𝒜 i ↔ x.val ∈ 𝒜 i := Iff.rfl

/-- The map on corners induced by a graded algebra map preserves degrees. -/
theorem cornerAlgHom_mem_grading {B : Type*} [Semiring B] [Algebra R B]
    {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B} {e' : B} (he' : IsIdempotentElem e')
    (f : A →ₐ[R] B) (hf : ∀ ⦃i : ι⦄ ⦃a : A⦄, a ∈ 𝒜 i → f a ∈ ℬ i)
    (heq : f e = e') {i : ι} {a : he.Corner} (ha : a ∈ he.grading 𝒜 i) :
    he.cornerAlgHom he' f heq a ∈ he'.grading ℬ i := by
  rw [mem_grading_iff, val_cornerAlgHom_apply]
  exact hf ((he.mem_grading_iff 𝒜 i a).1 ha)

section GradedRing

variable [AddMonoid ι] [DecidableEq ι] {σ : Type*} [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ι → σ) [GradedRing 𝒜]

/-- Every homogeneous component of a corner element remains in the corner. -/
theorem decompose_mem_corner (he₀ : e ∈ 𝒜 0) (i : ι) (x : he.Corner) :
    (DirectSum.decompose 𝒜 x.val i : A) ∈ Subsemigroup.corner e := by
  apply (Subsemigroup.mem_corner_iff he).mpr
  constructor
  · simpa only [he.mul_corner_val] using
      (DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 he₀ (b := x.val) (j := i)).symm
  · simpa only [he.corner_val_mul] using
      (DirectSum.coe_decompose_mul_of_right_mem_zero 𝒜 he₀ (a := x.val) (i := i)).symm

end GradedRing

variable [AddMonoid ι] (𝒜 : ι → Submodule R A)
  (he₀ : e ∈ 𝒜 0)

section GradedMonoid

variable [SetLike.GradedMonoid 𝒜]

include he₀

/-- The induced pieces multiply with addition of degrees, with corner unit in degree zero. -/
theorem gradedMonoid : SetLike.GradedMonoid (he.grading 𝒜) where
  one_mem := he₀
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := 𝒜) hx hy

/-- Compression by a degree-zero idempotent preserves homogeneous pieces. -/
theorem compress_mem_grading {i : ι} {x : A} (hx : x ∈ 𝒜 i) :
    he.compress x ∈ he.grading 𝒜 i := by
  rw [mem_grading_iff, val_compress]
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded he₀ hx) he₀

/-- Compression by a degree-zero idempotent maps each piece onto the corresponding corner
piece. -/
theorem map_compressLinearMap_grading (i : ι) :
    (𝒜 i).map (he.compressLinearMap (R := R)) = he.grading 𝒜 i := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [compressLinearMap_apply]
    exact he.compress_mem_grading 𝒜 he₀ hx
  · intro x hx
    exact ⟨x.val, (he.mem_grading_iff 𝒜 i x).mp hx, by
      rw [compressLinearMap_apply, compress_val]⟩

end GradedMonoid

include he₀ in
/-- Taking the corner at a degree-zero idempotent commutes with taking the image of each
homogeneous piece under an algebra homomorphism. -/
theorem grading_map {B : Type*} [Semiring B] [Algebra R B] [SetLike.GradedMonoid 𝒜]
    (f : A →ₐ[R] B) (i : ι) :
    (he.map f).grading (fun j => (𝒜 j).map f.toLinearMap) i =
      (he.grading 𝒜 i).map (he.cornerAlgHom (he.map f) f rfl).toLinearMap := by
  apply le_antisymm
  · intro x hx
    rw [mem_grading_iff, Submodule.mem_map] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    rw [AlgHom.toLinearMap_apply] at hbx
    refine Submodule.mem_map.mpr ⟨he.compress b, he.compress_mem_grading 𝒜 he₀ hb, ?_⟩
    rw [AlgHom.toLinearMap_apply, he.cornerAlgHom_compress, hbx, (he.map f).compress_val]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    rw [mem_grading_iff] at ha
    rw [mem_grading_iff, AlgHom.toLinearMap_apply, val_cornerAlgHom_apply]
    exact Submodule.mem_map_of_mem ha

variable [DecidableEq ι] [GradedAlgebra 𝒜]

include he₀

/-- The pieces inherited by a corner at a degree-zero idempotent form an internal direct sum. -/
theorem isInternal_grading : DirectSum.IsInternal (he.grading 𝒜) :=
  -- The nonunital subsemiring inclusion has the same underlying subtype as the corner ring.
  TauCeti.DirectSum.isInternal_comap 𝒜 (he.grading 𝒜)
    (NonUnitalSubsemiringClass.subtype (NonUnitalSubsemiring.corner e)) Subtype.val_injective
    (fun _ _ => Iff.rfl) fun i x => ⟨⟨_, he.decompose_mem_corner 𝒜 he₀ i x⟩, rfl⟩

/-- The grading of a corner at a degree-zero idempotent. -/
@[instance_reducible]
def gradedAlgebra : GradedAlgebra (he.grading 𝒜) := by
  letI := he.gradedMonoid 𝒜 he₀
  exact (he.isInternal_grading 𝒜 he₀).gradedAlgebra

variable [GradedAlgebra (he.grading 𝒜)]

omit he₀ in
/-- Homogeneous projection in the corner is homogeneous projection in the ambient algebra. -/
@[simp]
theorem val_decompose_grading (x : he.Corner) (i : ι) :
    (DirectSum.decompose (he.grading 𝒜) x i : he.Corner).val =
      (DirectSum.decompose 𝒜 x.val i : A) :=
  -- Use the additive inclusion: corner inclusion need not preserve the ambient unit.
  TauCeti.DirectSum.map_decompose_restrict 𝒜 (he.grading 𝒜)
    (NonUnitalSubsemiringClass.subtype (NonUnitalSubsemiring.corner e))
    (fun _ _ hx => hx) i x

/-- Compression to a central degree-zero corner, as a graded algebra map. -/
def compressGradedAlgHom (hc : IsMulCentral e) : 𝒜 →ₐᵍ[R] he.grading 𝒜 where
  __ := he.compressAlgHom R hc
  map_mem {i} {x} hx := by
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, compressAlgHom_apply] using
      he.compress_mem_grading 𝒜 he₀ hx

@[simp]
theorem compressGradedAlgHom_toAlgHom (hc : IsMulCentral e) :
    (he.compressGradedAlgHom 𝒜 he₀ hc).toAlgHom = he.compressAlgHom R hc := (rfl)

/-- Compression is surjective on each homogeneous piece. -/
theorem surjective_compressGradedAlgHom_on_piece (hc : IsMulCentral e) (i : ι)
    (x : he.Corner) (hx : x ∈ he.grading 𝒜 i) :
    ∃ y ∈ 𝒜 i, he.compressGradedAlgHom 𝒜 he₀ hc y = x :=
  ⟨x.val, hx, he.compressAlgHom_val R hc x⟩

end IsIdempotentElem

namespace GradedAlgHom

variable {R A B ι : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
  [Algebra R B] [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → Submodule R A} {ℬ : ι → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : 𝒜 →ₐᵍ[R] ℬ)

/-- A graded algebra map `f : A → B`, read in the corner of `B` at the idempotent `1`. Induction
along it, in the sense of maps into corner rings, is extension of scalars along `f`. -/
def toCornerOne : A →ₐ[R] (IsIdempotentElem.one : IsIdempotentElem (1 : B)).Corner :=
  (IsIdempotentElem.one.compressAlgHom R (Set.mem_center_iff.mp Set.one_mem_center)).comp
    f.toAlgHom

@[simp]
theorem val_toCornerOne_apply (a : A) : (f.toCornerOne a).val = f a := by
  rw [toCornerOne, AlgHom.comp_apply, IsIdempotentElem.val_compressAlgHom, one_mul,
    GradedAlgHom.coe_toAlgHom]

/-- `GradedAlgHom.toCornerOne` preserves degrees. -/
theorem toCornerOne_mem_grading ⦃i : ι⦄ ⦃a : A⦄ (ha : a ∈ 𝒜 i) :
    f.toCornerOne a ∈ IsIdempotentElem.one.grading ℬ i := by
  rw [IsIdempotentElem.mem_grading_iff, val_toCornerOne_apply]
  exact f.map_mem ha

end GradedAlgHom
