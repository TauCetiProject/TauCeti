/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.DedekindDomain.SInteger.Inclusion
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.Localization.Integral

/-!
# Localization and norms in extensions of rings of `S`-integers

In an integral extension, enlarge the set of inverted primes in the base and invert exactly the
primes above it in the extension. The canonical inclusions form a pushout square of algebras
for every enlargement `S ⊆ T`, by `IsDedekindDomain.isPushout_integer_primesAbove_of_subset`.
If the base enlargement is a localization, the upper enlargement is a localization at the
images of the same denominators. For finite extensions with this localization presentation,
extension of ideal classes along the horizontal maps commutes with the relative class-group
norm. If the starting extension of rings of `S`-integers is module-finite and `ClassGroup R` is
torsion,
`IsDedekindDomain.relNorm_integer_primesAbove_map_inclusion` gives this square for the canonical
inclusions for every enlargement `S ⊆ T`. Finiteness persists under enlargement by
`IsDedekindDomain.finite_integer_primesAbove_of_subset`.

The two inputs are localization of the integral closure
(`TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure`) and localization of the
relative ideal norm (`Ideal.spanIntNorm_localization`), applied on integral representatives
of ideal classes. The pushout for arbitrary enlargements instead uses the spanning theorem
`IsDedekindDomain.mem_span_of_mem_integer_primesAbove` and injectivity under tensoring with a
flat module (`Module.Flat.rTensor_preserves_injective_linearMap`).
-/

public section

open IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain

variable {R B K L : Type*} [CommRing R] [CommRing B] [IsDedekindDomain R]
  [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field K] [Field L] [Algebra R K] [Algebra B L] [IsFractionRing R K]
  [IsFractionRing B L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]
  {S T : Set (HeightOneSpectrum R)}

omit [Algebra R L] [IsScalarTower R K L] in
private theorem isScalarTower_integer_field
    [Algebra (S.integer K) (T.integer K)] [IsScalarTower R (S.integer K) (T.integer K)] :
    IsScalarTower (S.integer K) (T.integer K) L :=
  .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (S.integer K) K L,
      IsScalarTower.algebraMap_apply (T.integer K) K L]
    rw [Subalgebra.algebraMap_def, Subalgebra.algebraMap_def]
    exact congrArg (algebraMap K L) (coe_algebraMap_integer K x).symm

section Localization

variable [Algebra (S.integer K) (T.integer K)] [IsScalarTower R (S.integer K) (T.integer K)]
  [Algebra ((primesAbove R B S).integer L) ((primesAbove R B T).integer L)]
  [IsScalarTower B ((primesAbove R B S).integer L) ((primesAbove R B T).integer L)]

/-- When enlarging the inverted primes localizes the base ring of `S`-integers at `M`,
the induced enlargement upstairs localizes the upper ring of `S`-integers at the image of `M`. -/
theorem integer_primesAbove_isLocalization (M : Submonoid (S.integer K))
    [IsLocalization M (T.integer K)] :
    IsLocalization (Algebra.algebraMapSubmonoid ((primesAbove R B S).integer L) M)
      ((primesAbove R B T).integer L) := by
  have := isScalarTower_integer_field (R := R) (K := K) (L := L) (S := S) (T := T)
  have : IsScalarTower ((primesAbove R B S).integer L) ((primesAbove R B T).integer L) L :=
    .of_algebraMap_eq fun x ↦ by
      rw [Subalgebra.algebraMap_def]
      exact (coe_algebraMap_integer L x).symm
  exact TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure
    (Rₘ := (T.integer K)) (L := L)

variable [Algebra (S.integer K) ((primesAbove R B T).integer L)]
  [IsScalarTower (S.integer K) (T.integer K) ((primesAbove R B T).integer L)]
  [IsScalarTower (S.integer K) ((primesAbove R B S).integer L) ((primesAbove R B T).integer L)]

/-- Enlarging the inverted primes gives a pushout square, with both sets of inverted primes
upstairs taken to be the full inverse images of those downstairs. No localization presentation
or torsion condition on the class group is required. -/
theorem isPushout_integer_primesAbove :
    Algebra.IsPushout (S.integer K) ((primesAbove R B S).integer L)
      (T.integer K) ((primesAbove R B T).integer L) := by
  have := isScalarTower_integer_field (R := R) (K := K) (L := L) (S := S) (T := T)
  let f := (IsScalarTower.toAlgHom (S.integer K) ((primesAbove R B S).integer L)
    ((primesAbove R B T).integer L)).toLinearMap
  let j := (IsScalarTower.toAlgHom (T.integer K) ((primesAbove R B T).integer L) L).toLinearMap
  let ι := (IsScalarTower.toAlgHom (S.integer K) ((primesAbove R B S).integer L) L).toLinearMap
  have hι : Function.Injective ι :=
    IsIntegralClosure.algebraMap_injective _ (S.integer K) L
  have hj : Function.Injective j :=
    IsIntegralClosure.algebraMap_injective _ (T.integer K) L
  -- Flatness preserves the inclusion into the fraction field after tensoring.
  have hinj : Function.Injective (f.liftBaseChange (T.integer K)) := by
    have := isScalarTower_integer_field (R := R) (K := K) (L := K) (S := S) (T := T)
    let k := (Algebra.linearMap (T.integer K) K).restrictScalars (S.integer K)
    have heq : j ∘ f.liftBaseChange (T.integer K) =
        ι.liftBaseChange K ∘ k.rTensor ((primesAbove R B S).integer L) := by
      funext x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [f, j, ι, k, Algebra.smul_def, coe_algebraMap_integer]
      | add x y hx hy => simpa only [Function.comp_apply, map_add] using congrArg₂ (· + ·) hx hy
    apply Function.Injective.of_comp (f := j)
    rw [heq]
    exact (ι.liftBaseChange_injective (nonZeroDivisors (S.integer K)) hι).comp
      (Module.Flat.rTensor_preserves_injective_linearMap k
        (FaithfulSMul.algebraMap_injective (T.integer K) K))
  -- The image contains `B`, which spans the enlarged ring of integers.
  have hsurj : Function.Surjective (f.liftBaseChange (T.integer K)) := by
    intro x
    suffices hx : (x : L) ∈ (LinearMap.range (f.liftBaseChange (T.integer K))).map j by
      obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hx
      exact ⟨z, hj hy⟩
    apply (Submodule.span_le.mpr ?_) (mem_span_of_mem_integer_primesAbove L T x.property)
    rintro _ ⟨b, rfl⟩
    refine ⟨_, ⟨TensorProduct.tmul (S.integer K) 1
      (algebraMap B ((primesAbove R B S).integer L) b), rfl⟩, ?_⟩
    simp [f, j, coe_algebraMap_integer]
  exact Algebra.IsPushout.symm ⟨IsBaseChange.iff_liftBaseChange_bijective.mpr ⟨hinj, hsurj⟩⟩

variable [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]

/-- For a module-finite extension of the starting rings of `S`-integers, the relative norm
commutes with enlargement at matching denominators. The inverted primes upstairs are the full
inverse images of those downstairs; finiteness after enlargement follows by localization. -/
theorem relNorm_integer_primesAbove_map_eq_map_relNorm
    (M : Submonoid (S.integer K)) [IsLocalization M (T.integer K)]
    (c : ClassGroup ((primesAbove R B S).integer L)) :
    letI := integer_primesAbove_isLocalization (B := B) (L := L) (T := T) M
    letI := Module.Finite.of_isLocalization (S.integer K) ((primesAbove R B S).integer L) M
      (Rₚ := T.integer K) (Sₚ := (primesAbove R B T).integer L)
    ClassGroup.relNorm (T.integer K)
        (ClassGroup.map (algebraMap ((primesAbove R B S).integer L)
          ((primesAbove R B T).integer L)) (algebraMap_integer_injective L) c) =
      ClassGroup.map (algebraMap (S.integer K) (T.integer K))
        (algebraMap_integer_injective K) (ClassGroup.relNorm (S.integer K) c) := by
  have := integer_primesAbove_isLocalization (B := B) (L := L) (T := T) M
  exact ClassGroup.relNorm_map_eq_map_relNorm c M

end Localization

/-- The canonical inclusions for `S ⊆ T` form a pushout square of rings of `S`-integers,
without a torsion or finiteness assumption. The upper sets are the full inverse images. -/
theorem isPushout_integer_primesAbove_of_subset (h : S ⊆ T) :
    let f := Subalgebra.inclusion (Set.integer_mono K h)
    let g := Subalgebra.inclusion (Set.integer_mono L (primesAbove_mono R B h))
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := ((algebraMap (T.integer K) ((primesAbove R B T).integer L)).comp f.toRingHom).toAlgebra
    letI : IsScalarTower (S.integer K) (T.integer K) ((primesAbove R B T).integer L) :=
      .of_algebraMap_eq' (by simp only [RingHom.algebraMap_toAlgebra])
    letI : IsScalarTower (S.integer K) ((primesAbove R B S).integer L)
        ((primesAbove R B T).integer L) :=
      .of_algebraMap_eq' (by
        simp only [RingHom.algebraMap_toAlgebra]
        exact algebraMap_integer_primesAbove_comp_inclusion K L h)
    Algebra.IsPushout (S.integer K) ((primesAbove R B S).integer L)
      (T.integer K) ((primesAbove R B T).integer L) := by
  intro f g
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := ((algebraMap (T.integer K) ((primesAbove R B T).integer L)).comp f.toRingHom).toAlgebra
  have : IsScalarTower (S.integer K) (T.integer K) ((primesAbove R B T).integer L) :=
    .of_algebraMap_eq' (by simp only [RingHom.algebraMap_toAlgebra])
  have : IsScalarTower (S.integer K) ((primesAbove R B S).integer L)
      ((primesAbove R B T).integer L) :=
    .of_algebraMap_eq' (by
      simp only [RingHom.algebraMap_toAlgebra]
      exact algebraMap_integer_primesAbove_comp_inclusion K L h)
  have : IsScalarTower R (S.integer K) (T.integer K) :=
    Subalgebra.inclusion.isScalarTower_left (Set.integer_mono K h) R
  have : IsScalarTower B ((primesAbove R B S).integer L) ((primesAbove R B T).integer L) :=
    Subalgebra.inclusion.isScalarTower_left (Set.integer_mono L (primesAbove_mono R B h)) B
  exact isPushout_integer_primesAbove

variable [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]

/-- Finiteness of the extension of rings of `S`-integers persists when enlarging the inverted
primes, with the full inverse images of the base primes inverted upstairs. -/
theorem finite_integer_primesAbove_of_subset (h : S ⊆ T) :
    Module.Finite (T.integer K) ((primesAbove R B T).integer L) := by
  let f := Subalgebra.inclusion (Set.integer_mono K h)
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R (S.integer K) (T.integer K) :=
    Subalgebra.inclusion.isScalarTower_left (Set.integer_mono K h) R
  have := isScalarTower_integer_field (R := R) (K := K) (L := L) (S := S) (T := T)
  let ι := (IsScalarTower.toAlgHom (S.integer K) ((primesAbove R B S).integer L) L).toLinearMap
  have hfg : (LinearMap.range ι).FG := by simp
  let P := Submodule.span (T.integer K) (LinearMap.range ι : Set L)
  have : Module.Finite (T.integer K) P := Module.Finite.of_fg hfg.span
  let j := (IsScalarTower.toAlgHom (T.integer K) ((primesAbove R B T).integer L) L).toLinearMap
  have hj : Function.Injective j := by
    intro x y hxy
    simp only [j, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply,
      Subalgebra.algebraMap_eq] at hxy
    exact Subtype.val_injective hxy
  refine Module.Finite.of_injective (j.codRestrict P fun x ↦ ?_)
    ((LinearMap.injective_codRestrict_iff _).mpr hj)
  apply (Submodule.span_le.mpr ?_) (mem_span_of_mem_integer_primesAbove L T x.property)
  rintro _ ⟨b, rfl⟩
  exact Submodule.subset_span ⟨algebraMap B ((primesAbove R B S).integer L) b, by simp [ι]⟩

/-- For a module-finite extension of the starting rings of `S`-integers and a base ring with
torsion class group, the relative norm commutes with the canonical inclusions for every
enlargement `S ⊆ T`. -/
theorem relNorm_integer_primesAbove_map_inclusion [Fact (IsMulTorsion (ClassGroup R))]
    (h : S ⊆ T) (c : ClassGroup ((primesAbove R B S).integer L)) :
    letI := finite_integer_primesAbove_of_subset (B := B) (K := K) (L := L) h
    ClassGroup.relNorm (T.integer K)
        (ClassGroup.map (Subalgebra.inclusion
          (Set.integer_mono L (primesAbove_mono R B h))).toRingHom
          (Subalgebra.inclusion_injective (Set.integer_mono L (primesAbove_mono R B h))) c) =
      ClassGroup.map (Subalgebra.inclusion (Set.integer_mono K h)).toRingHom
        (Subalgebra.inclusion_injective (Set.integer_mono K h))
        (ClassGroup.relNorm (S.integer K) c) := by
  let f := Subalgebra.inclusion (Set.integer_mono K h)
  let g := Subalgebra.inclusion (Set.integer_mono L (primesAbove_mono R B h))
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := ((algebraMap (T.integer K) ((primesAbove R B T).integer L)).comp f.toRingHom).toAlgebra
  have : IsScalarTower R (S.integer K) (T.integer K) :=
    Subalgebra.inclusion.isScalarTower_left (Set.integer_mono K h) R
  have : IsScalarTower B ((primesAbove R B S).integer L) ((primesAbove R B T).integer L) :=
    Subalgebra.inclusion.isScalarTower_left (Set.integer_mono L (primesAbove_mono R B h)) B
  have : IsScalarTower (S.integer K) (T.integer K) ((primesAbove R B T).integer L) :=
    .of_algebraMap_eq' (by simp only [RingHom.algebraMap_toAlgebra])
  have : IsScalarTower (S.integer K) ((primesAbove R B S).integer L)
      ((primesAbove R B T).integer L) :=
    .of_algebraMap_eq' (by
      simp only [RingHom.algebraMap_toAlgebra]
      exact algebraMap_integer_primesAbove_comp_inclusion K L h)
  let M := Algebra.algebraMapSubmonoid (S.integer K) (Localization.submonoid T)
  have : IsLocalization M (T.integer K) :=
    integer_isLocalization_algebraMapSubmonoid K (Localization.submonoid T)
  simpa only [RingHom.algebraMap_toAlgebra] using
    relNorm_integer_primesAbove_map_eq_map_relNorm (T := T) M c

end IsDedekindDomain
