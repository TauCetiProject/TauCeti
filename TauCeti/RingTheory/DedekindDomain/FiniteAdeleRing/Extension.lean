/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension
import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# The finite adele ring along an integral extension of Dedekind domains

Let `B / R` be an integral extension of Dedekind domains with fraction fields `L / K`. Every
height-one prime `w` of `B` lies over the height-one prime `w.under R` of `R`, and the completion
maps `K_{w.under R} → L_w` (`HeightOneSpectrum.adicCompletionExtension`) carry integers to
integers. Placewise, they assemble into a ring homomorphism of finite adele rings
`𝔸_K^∞ → 𝔸_L^∞`, sending `(a_v)_v` to `(a_{w.under R})_w`. The restricted-product condition is
preserved because only finitely many primes of `B` lie over each prime of `R`.

This is the map along which the finite adeles and finite ideles of `K` and `L` are compared, for
instance under base change and norm.

## Main results

* `IsDedekindDomain.finiteAdeleExtension`: the extension map `𝔸_K^∞ →+* 𝔸_L^∞`.
* `IsDedekindDomain.continuous_finiteAdeleExtension`: it is continuous.
* `IsDedekindDomain.finiteAdeleExtension_mem_integralAdeles_iff`: it preserves and reflects
  integrality.
* `IsDedekindDomain.finiteAdeleExtension_injective`: it is injective.
* `IsDedekindDomain.isClosedEmbedding_finiteAdeleExtension`: it is a closed embedding.
* `IsDedekindDomain.finiteAdeleExtension_algebraMap`: it extends `K → L` along the diagonal
  embeddings.
* `IsDedekindDomain.finiteAdeleExtensionAlgHom`: the extension map as a homomorphism of
  `K`-algebras.
* `IsDedekindDomain.eq_finiteAdeleExtension_of_continuous`: it is the only continuous ring
  homomorphism with that property, because `K` is dense in its finite adeles.
* `IsDedekindDomain.finiteAdeleExtension_comp`,
  `IsDedekindDomain.finiteAdeleExtension_self`: the tower composition and identity laws.
* `IsDedekindDomain.finiteAdeleExtensionEquiv`: for an integral extension `B / R` of Dedekind
  domains with the same fraction field, the extension map is an isomorphism of topological algebras.
* `IsDedekindDomain.finiteAdeleExtensionAlgebra`: the induced algebra structure, available in the
  `FiniteAdeleExtension` scope.

## Provenance

The placewise construction follows the FLT project's finite-adele base change
(`FLT/DedekindDomain/FiniteAdeleRing/BaseChange.lean`, `FiniteAdeleRing.mapRingHom` and its
continuity lemma; Kevin Buzzard et al., Apache-2.0).
-/

public section

open Filter Topology

namespace IsDedekindDomain

variable (R K B L : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower R B L]

/-- The local extension maps preserve the integer subrings needed for the restricted product. -/
private theorem eventually_mapsTo_adicCompletionExtension :
    ∀ᶠ w : HeightOneSpectrum B in cofinite,
      Set.MapsTo (HeightOneSpectrum.adicCompletionExtension K L (w.under R) w)
        (HeightOneSpectrum.adicCompletionIntegers K (w.under R))
        (HeightOneSpectrum.adicCompletionIntegers L w) :=
  Eventually.of_forall fun w x hx ↦
    HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers K L (w.under R) w
      ⟨x, hx⟩

/-- The extension map of finite adele rings along an integral extension `B / R` of Dedekind
domains: the component at a height-one prime `w` of `B` is the image of the component at
`w.under R` under the completion map `K_{w.under R} → L_w`. -/
noncomputable def finiteAdeleExtension : FiniteAdeleRing R K →+* FiniteAdeleRing B L :=
  RestrictedProduct.mapAlongRingHom _ _ (HeightOneSpectrum.under R)
    (HeightOneSpectrum.tendsto_under_cofinite_of_isFractionRing R B K L)
    (fun w ↦ HeightOneSpectrum.adicCompletionExtension K L (w.under R) w)
    (eventually_mapsTo_adicCompletionExtension R K B L)

variable {R K B L} in
/-- The component of `finiteAdeleExtension R K B L a` at `w` is the image of the component of `a`
at `w.under R`. -/
@[simp]
theorem finiteAdeleExtension_apply (a : FiniteAdeleRing R K) (w : HeightOneSpectrum B) :
    finiteAdeleExtension R K B L a w =
      HeightOneSpectrum.adicCompletionExtension K L (w.under R) w (a (w.under R)) :=
  (rfl)

variable {R K B L} in
/-- The component of `finiteAdeleExtension R K B L a` at a prime `w` over `v` is the image of the
component of `a` at `v`. -/
theorem finiteAdeleExtension_apply_of_liesOver (a : FiniteAdeleRing R K) (v : HeightOneSpectrum R)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] :
    finiteAdeleExtension R K B L a w = v.adicCompletionExtension K L w (a v) := by
  obtain rfl : v = w.under R := (HeightOneSpectrum.under_eq_iff_liesOver.mpr inferInstance).symm
  exact finiteAdeleExtension_apply a w

/-- The extension map of finite adele rings is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdeleExtension : Continuous (finiteAdeleExtension R K B L) := by
  -- `mapAlongRingHom` is definitionally `mapAlong` on functions.
  apply RestrictedProduct.mapAlong_continuous
  case φ_cont => exact fun w ↦ HeightOneSpectrum.continuous_adicCompletionExtension K L _ w
  case hφ => exact eventually_mapsTo_adicCompletionExtension R K B L
  case hf => exact HeightOneSpectrum.tendsto_under_cofinite_of_isFractionRing R B K L

variable {R K B L} in
/-- The extension map of finite adele rings preserves and reflects integrality. -/
theorem finiteAdeleExtension_mem_integralAdeles_iff {a : FiniteAdeleRing R K} :
    finiteAdeleExtension R K B L a ∈ FiniteAdeleRing.integralAdeles B L ↔
      a ∈ FiniteAdeleRing.integralAdeles R K := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  simp only [FiniteAdeleRing.mem_integralAdeles]
  -- Each component of the image is the image of a component, and every prime of `R` lies under
  -- a prime of `B`.
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective R B v
    simpa [HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers_iff] using h w
  · simpa [HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers_iff] using
      h (w.under R)

/-- The extension map of finite adele rings extends `K → L` along the diagonal embeddings. -/
@[simp]
theorem finiteAdeleExtension_algebraMap (x : K) :
    finiteAdeleExtension R K B L (algebraMap K (FiniteAdeleRing R K) x) =
      algebraMap L (FiniteAdeleRing B L) (algebraMap K L x) := by
  ext w
  rw [finiteAdeleExtension_apply, FiniteAdeleRing.algebraMap_apply,
    FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.adicCompletionExtension_coe]

/-- The extension map of finite adele rings as a homomorphism of `K`-algebras. The `K`-algebra
structure on the finite adeles of `L` is an instance argument, and `IsScalarTower K L _` says that
it is the one that comes from the `L`-algebra structure. -/
noncomputable def finiteAdeleExtensionAlgHom [Algebra K (FiniteAdeleRing B L)]
    [IsScalarTower K L (FiniteAdeleRing B L)] : FiniteAdeleRing R K →ₐ[K] FiniteAdeleRing B L where
  toRingHom := finiteAdeleExtension R K B L
  commutes' x := (finiteAdeleExtension_algebraMap R K B L x).trans
    (IsScalarTower.algebraMap_apply K L (FiniteAdeleRing B L) x).symm

/-- The underlying map of `finiteAdeleExtensionAlgHom` is the extension map. -/
@[simp]
theorem coe_finiteAdeleExtensionAlgHom [Algebra K (FiniteAdeleRing B L)]
    [IsScalarTower K L (FiniteAdeleRing B L)] :
    ⇑(finiteAdeleExtensionAlgHom R K B L) = finiteAdeleExtension R K B L :=
  (rfl)

/-- The extension map of finite adele rings is injective. -/
theorem finiteAdeleExtension_injective : Function.Injective (finiteAdeleExtension R K B L) := by
  -- the image of a finite adele `a` is zero only if all the multiples `x a`, `x ∈ K`, are
  -- integral, which forces `a = 0`
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦
    FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦ ?_
  rw [← finiteAdeleExtension_mem_integralAdeles_iff (B := B) (L := L), map_mul, ha, mul_zero]
  exact zero_mem _

/-- Reading off the components embeds the integral finite adeles of `K`, viewed as the finite adeles
whose extension to `L` is integral, as a closed subset of the full product. -/
private theorem isClosedEmbedding_coe_comap_integralAdeles :
    IsClosedEmbedding fun a : (FiniteAdeleRing.integralAdeles B L).toSubring.toAddSubgroup.comap
      (finiteAdeleExtension R K B L).toAddMonoidHom ↦ ⇑(a : FiniteAdeleRing R K) := by
  have hmem {a : FiniteAdeleRing R K} :
      a ∈ (FiniteAdeleRing.integralAdeles B L).toSubring.toAddSubgroup.comap
        (finiteAdeleExtension R K B L).toAddMonoidHom ↔ ∀ v, a v ∈ v.adicCompletionIntegers K :=
    finiteAdeleExtension_mem_integralAdeles_iff.trans FiniteAdeleRing.mem_integralAdeles
  refine ⟨TauCeti.isEmbedding_restrictedProduct_coe_comp (T := Set.univ) (by simp)
    IsEmbedding.subtypeVal fun a v _ ↦ hmem.1 a.property v, ?_⟩
  convert isClosed_set_pi (s := fun v : HeightOneSpectrum R ↦
    (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (i := Set.univ)
      fun v _ ↦ Valued.isClosed_valuationSubring _
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨⟨x, .of_forall fun v ↦ hx v trivial⟩, hmem.2 fun v ↦ hx v trivial⟩, rfl⟩⟩
  rintro ⟨a, rfl⟩ v -
  exact hmem.1 a.property v

/-- The extension map of finite adele rings is a closed embedding. -/
theorem isClosedEmbedding_finiteAdeleExtension :
    IsClosedEmbedding (finiteAdeleExtension R K B L) := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  let f := (finiteAdeleExtension R K B L).toAddMonoidHom
  let U := (FiniteAdeleRing.integralAdeles B L).toSubring.toAddSubgroup
  -- It suffices to consider the restriction `g` of `f` to the integral finite adeles of `K`.
  refine AddMonoidHom.isClosedEmbedding_of_domRestrict (f := f) (U := U)
    (continuous_finiteAdeleExtension R K B L) (FiniteAdeleRing.isOpen_integralAdeles B L) ?_
  let g := f.domRestrict (U.comap f)
  have hg : Continuous g := (continuous_finiteAdeleExtension R K B L).comp continuous_subtypeVal
  -- Choose a prime `w v` over each `v`. Reading off the components of `g a` at the primes `w v`
  -- amounts to extending the components of `a` one by one, which is a closed embedding.
  choose w hw using HeightOneSpectrum.under_surjective R B
  have hlies (v) : (w v).asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (hw v)
  let q : FiniteAdeleRing B L → ∀ v : HeightOneSpectrum R, (w v).adicCompletion L :=
    fun b v ↦ b (w v)
  have hq : Continuous q := continuous_pi fun v ↦ RestrictedProduct.continuous_eval (w v)
  have hcomp : IsClosedEmbedding (q ∘ g) := by
    convert (IsClosedEmbedding.piMap fun v ↦
      HeightOneSpectrum.isClosedEmbedding_adicCompletionExtension K L v (w v)).comp
        (isClosedEmbedding_coe_comap_integralAdeles R K B L) using 1
    ext a v : 2
    exact finiteAdeleExtension_apply_of_liesOver (a : FiniteAdeleRing R K) v (w v)
  exact .of_continuous_injective_isClosedMap hg (.of_comp hcomp.injective)
    (isProperMap_of_comp_of_t2 hg hq hcomp.isProperMap).isClosedMap

/-- `finiteAdeleExtension` is the only continuous ring homomorphism of finite adele rings extending
`K → L` along the diagonal embeddings: by strong approximation `K` is dense in its finite adeles,
and the finite adeles of `L` are Hausdorff. -/
theorem eq_finiteAdeleExtension_of_continuous {f : FiniteAdeleRing R K →+* FiniteAdeleRing B L}
    (hf : Continuous f)
    (hfK : ∀ x : K, f (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)) :
    f = finiteAdeleExtension R K B L :=
  DFunLike.coe_injective <| (FiniteAdeleRing.denseRange_algebraMap R K).equalizer hf
    (continuous_finiteAdeleExtension R K B L) (funext fun x ↦ by simp [hfK])

/-- The extension maps of finite adele rings compose in a tower `K ⊆ L ⊆ M`. -/
@[simp]
theorem finiteAdeleExtension_comp (C M : Type*) [CommRing C] [IsDedekindDomain C] [Algebra B C]
    [Algebra.IsIntegral B C] [Field M] [Algebra L M] [Algebra B M] [IsScalarTower B L M]
    [Algebra C M] [IsFractionRing C M] [IsScalarTower B C M] [Algebra R C]
    [Algebra.IsIntegral R C] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
    [IsScalarTower R C M] [IsScalarTower K L M] :
    (finiteAdeleExtension B L C M).comp (finiteAdeleExtension R K B L) =
      finiteAdeleExtension R K C M :=
  eq_finiteAdeleExtension_of_continuous R K C M
    ((continuous_finiteAdeleExtension B L C M).comp (continuous_finiteAdeleExtension R K B L))
    fun x ↦ by simp [← IsScalarTower.algebraMap_apply]

/-- Extension of finite adeles along the identity extension is the identity map. -/
@[simp]
theorem finiteAdeleExtension_self :
    finiteAdeleExtension R K R K = RingHom.id (FiniteAdeleRing R K) := by
  symm
  apply eq_finiteAdeleExtension_of_continuous R K R K continuous_id
  intro x
  simp

/-- The algebra structure on finite adeles induced by `finiteAdeleExtension`, available in the
`FiniteAdeleExtension` scope. -/
@[reducible]
noncomputable def finiteAdeleExtensionAlgebra :
    Algebra (FiniteAdeleRing R K) (FiniteAdeleRing B L) :=
  (finiteAdeleExtension R K B L).toAlgebra

scoped[FiniteAdeleExtension] attribute [instance]
  IsDedekindDomain.finiteAdeleExtensionAlgebra

open scoped FiniteAdeleExtension

/-- The algebra map of `finiteAdeleExtensionAlgebra` is the finite extension map. -/
@[simp]
theorem algebraMap_finiteAdeleExtensionAlgebra :
    algebraMap (FiniteAdeleRing R K) (FiniteAdeleRing B L) =
      finiteAdeleExtension R K B L :=
  RingHom.algebraMap_toAlgebra _

section ChangeOfIntegers

variable (R K B : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Algebra B K] [IsFractionRing B K] [IsScalarTower R B K]

/-- **Change of the ring of integers.** If `B / R` is an integral extension of Dedekind domains with
the same fraction field `K`, for example `𝓞 ℚ / ℤ`, then the extension map is an isomorphism between
the finite adele rings of `K` formed with `R` and with `B`. -/
noncomputable def finiteAdeleExtensionEquiv : FiniteAdeleRing R K ≃A[K] FiniteAdeleRing B K :=
  -- Both rings are the integral closure of `R` in `K`, so `R` is an integral extension of `B` too.
  have : IsIntegralClosure B R K := .of_isIntegrallyClosed B R K
  let e : R ≃ₐ[R] B := IsIntegralClosure.equiv R R K B
  letI : Algebra B R := e.symm.toRingHom.toAlgebra
  have h (b : B) : algebraMap R B (algebraMap B R b) = b :=
    (e.commutes _).symm.trans (e.apply_symm_apply b)
  have : IsScalarTower B R K := .of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply R B K, h]
  have : Algebra.IsIntegral B R := .of_surjective (Algebra.ofId B R) e.symm.surjective
  { RingEquiv.ofRingHom (finiteAdeleExtension R K B K) (finiteAdeleExtension B K R K)
      (by simp) (by simp) with
    map_smul' x a := by simp [Algebra.smul_def]
    continuous_toFun := continuous_finiteAdeleExtension R K B K
    continuous_invFun := continuous_finiteAdeleExtension B K R K }

/-- The change of the ring of integers is the extension map. -/
@[simp]
theorem coe_finiteAdeleExtensionEquiv :
    ⇑(finiteAdeleExtensionEquiv R K B) = finiteAdeleExtension R K B K :=
  (rfl)

variable {R K B}

/-- The inverse of the change of the ring of integers is a left inverse of the extension map. -/
@[simp]
theorem finiteAdeleExtensionEquiv_symm_finiteAdeleExtension (a : FiniteAdeleRing R K) :
    (finiteAdeleExtensionEquiv R K B).symm (finiteAdeleExtension R K B K a) = a :=
  (finiteAdeleExtensionEquiv R K B).symm_apply_apply a

/-- The inverse of the change of the ring of integers is a right inverse of the extension map. -/
@[simp]
theorem finiteAdeleExtension_finiteAdeleExtensionEquiv_symm (b : FiniteAdeleRing B K) :
    finiteAdeleExtension R K B K ((finiteAdeleExtensionEquiv R K B).symm b) = b :=
  (finiteAdeleExtensionEquiv R K B).apply_symm_apply b

end ChangeOfIntegers

end IsDedekindDomain
