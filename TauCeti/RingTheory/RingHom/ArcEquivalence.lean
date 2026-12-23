/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-!
# Arc-equivalences relative to an element

Fix an element `t` of a commutative ring `A`. A homomorphism `f : R →ₐ[A] S` of `A`-algebras is an
*arc_t-equivalence* when precomposition with `f` is a bijection from `A`-algebra homomorphisms
`S →ₐ[A] V` to `A`-algebra homomorphisms `R →ₐ[A] V`, for every absolutely integrally closed
valuation domain `V` of rank at most one over `A` in which `t` is nonzero and which is `t`-adically
complete. As `V` is nonzero and `t`-adically separated, `t` is then not a unit of `V`, so that `V`
has rank exactly one and `t` is a pseudouniformizer. The test rings are those of the arc-topology
(`RingHom.IsArcCover`) with these further conditions, and they live in the universe of `R` and `S`.

An arc_t-equivalence does not see the difference between an `A`-algebra and the usual ways to
improve it: the quotient by its `t`-power torsion, its integral closure in the localization away
from `t`, and its `t`-adic completion. This permits changes of the model of an `A`-algebra in
statements about its completed generic fibre.

## Main definitions

* `AlgHom.IsArcEquivalence f t`: the homomorphism `f` of `A`-algebras is an arc_t-equivalence.

## Main results

* `AlgHom.IsArcEquivalence.comp`, `AlgHom.IsArcEquivalence.comp_left_iff`,
  `AlgHom.IsArcEquivalence.comp_right_iff`: arc_t-equivalences compose and satisfy two-out-of-three.
* `AlgHom.isArcEquivalence_restrictScalars_iff`: the notion does not depend on the base ring.
* `AlgHom.IsArcEquivalence.tensorProduct`: arc_t-equivalences are stable under base change.
* `AlgHom.IsArcEquivalence.of_isIntegral_of_bijective_awayMap`: an integral homomorphism which is
  bijective after inverting `t` is an arc_t-equivalence.
* `AlgHom.IsArcEquivalence.of_surjective`, `AlgHom.isArcEquivalence_mkₐ_torsion'`: a surjection
  whose kernel is `t`-power torsion, for example the quotient by all `t`-power torsion, is an
  arc_t-equivalence.
* `Subalgebra.isArcEquivalence_of_le_integralClosure`,
  `AlgHom.isArcEquivalence_integralClosure`: the homomorphism from `R` to its integral closure in
  `R[1/t]`, or to any intermediate algebra, is an arc_t-equivalence.
* `AlgHom.IsArcEquivalence.of_bijective_adicCompletionMap`,
  `AlgHom.isArcEquivalence_adicCompletion`: a homomorphism inducing a bijection of `t`-adic
  completions, for example `R → R̂`, is an arc_t-equivalence.
* `AlgHom.not_isArcEquivalence_of_isUnit`: a homomorphism from a test ring to an algebra in which
  `t` is a unit is not an arc_t-equivalence.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), Definition 6.19 and
  Example 6.20.
-/

public section

universe u

open TauCeti
open scoped TensorProduct

namespace AlgHom

variable {A : Type*} {R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
  [Algebra A R] [Algebra A S] [Algebra A T] {t : A}

/-- A homomorphism `f : R →ₐ[A] S` is an *arc_t-equivalence*, for `t : A`, if precomposition with
`f` is a bijection from `S →ₐ[A] V` to `R →ₐ[A] V` for every `t`-adically complete absolutely
integrally closed valuation domain `V` over `A` of rank at most one in which `t` is nonzero. Such
a `t` is not a unit of `V`, because `V` is `t`-adically separated. The test rings live in the
universe of `R` and `S`. -/
def IsArcEquivalence (f : R →ₐ[A] S) (t : A) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    [IsAbsolutelyIntegrallyClosed V] [Algebra A V]
    [IsAdicComplete (Ideal.span {algebraMap A V t}) V],
    algebraMap A V t ≠ 0 → Function.Bijective fun g : S →ₐ[A] V ↦ g.comp f

/-- Unfolding `AlgHom.IsArcEquivalence`. -/
theorem isArcEquivalence_iff (f : R →ₐ[A] S) (t : A) :
    f.IsArcEquivalence t ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
        [IsAbsolutelyIntegrallyClosed V] [Algebra A V]
        [IsAdicComplete (Ideal.span {algebraMap A V t}) V],
        algebraMap A V t ≠ 0 → Function.Bijective fun g : S →ₐ[A] V ↦ g.comp f :=
  Iff.rfl

namespace IsArcEquivalence

/-- Bijective homomorphisms are arc_t-equivalences. -/
theorem of_bijective {f : R →ₐ[A] S} (hf : Function.Bijective f) : f.IsArcEquivalence t := by
  intro V _ _ _ _ _ _ _ _
  let e := AlgEquiv.ofBijective f hf
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun g ↦ g.comp (e.symm : S →ₐ[A] R), fun g ↦ AlgHom.ext fun s ↦ ?_,
      fun g ↦ AlgHom.ext fun r ↦ ?_⟩
  · exact congrArg g (e.apply_symm_apply s)
  · exact congrArg g (e.symm_apply_apply r)

/-- The identity is an arc_t-equivalence. -/
protected theorem id : (AlgHom.id A R).IsArcEquivalence t :=
  of_bijective Function.bijective_id

/-- If `f` is an arc_t-equivalence, then `g ∘ f` is one if and only if `g` is one. -/
theorem comp_right_iff {f : R →ₐ[A] S} (hf : f.IsArcEquivalence t) {g : S →ₐ[A] T} :
    (g.comp f).IsArcEquivalence t ↔ g.IsArcEquivalence t :=
  forall_congr' fun V ↦ by
    refine forall₄_congr fun _ _ _ _ ↦ forall₄_congr fun _ _ _ ht ↦ ?_
    simpa only [Function.comp_def, AlgHom.comp_assoc] using
      Function.Bijective.of_comp_iff' (hf V ht) fun k : T →ₐ[A] V ↦ k.comp g

/-- If `g` is an arc_t-equivalence, then `g ∘ f` is one if and only if `f` is one. -/
theorem comp_left_iff {g : S →ₐ[A] T} (hg : g.IsArcEquivalence t) {f : R →ₐ[A] S} :
    (g.comp f).IsArcEquivalence t ↔ f.IsArcEquivalence t :=
  forall_congr' fun V ↦ by
    refine forall₄_congr fun _ _ _ _ ↦ forall₄_congr fun _ _ _ ht ↦ ?_
    simpa only [Function.comp_def, AlgHom.comp_assoc] using
      Function.Bijective.of_comp_iff (fun k : S →ₐ[A] V ↦ k.comp f) (hg V ht)

/-- Arc_t-equivalences compose. -/
protected theorem comp {f : R →ₐ[A] S} {g : S →ₐ[A] T} (hg : g.IsArcEquivalence t)
    (hf : f.IsArcEquivalence t) : (g.comp f).IsArcEquivalence t :=
  hf.comp_right_iff.mpr hg

end IsArcEquivalence

section BaseRing

variable {A' : Type*} [CommRing A'] [Algebra A A'] [Algebra A' R] [Algebra A' S]
  [IsScalarTower A A' R] [IsScalarTower A A' S]

/-- **Independence of the base ring.** Let `f` be a homomorphism of `A'`-algebras, for an
`A`-algebra `A'`. Then `f` is an arc_t-equivalence over `A` if and only if it is one over `A'`, for
the image of `t` in `A'`. -/
theorem isArcEquivalence_restrictScalars_iff (f : R →ₐ[A'] S) :
    (f.restrictScalars A).IsArcEquivalence t ↔ f.IsArcEquivalence (algebraMap A A' t) := by
  -- An `A`-algebra map `k` such that `k ∘ f` is `A'`-linear is itself `A'`-linear.
  have key {V : Type u} [CommRing V] [Algebra A V] [Algebra A' V] (k : S →ₐ[A] V)
      (g : R →ₐ[A'] V) (h : ∀ r, k (f r) = g r) (a : A') :
      k (algebraMap A' S a) = algebraMap A' V a := by
    rw [← f.commutes, h, g.commutes]
  refine ⟨fun h V _ _ _ _ _ _ _ ht ↦ ?_, fun h V _ _ _ _ _ _ _ ht ↦ ?_⟩
  · let : Algebra A V := Algebra.compHom V (algebraMap A A')
    have : IsScalarTower A A' V := .of_algebraMap_eq' rfl
    rw [← IsScalarTower.algebraMap_apply A A' V] at ht
    have : IsAdicComplete (Ideal.span {algebraMap A V t}) V := by
      rwa [IsScalarTower.algebraMap_apply A A' V]
    have hbij := h V ht
    refine ⟨fun g₁ g₂ hg ↦ AlgHom.restrictScalars_injective A (hbij.1 ?_), fun g ↦ ?_⟩
    · exact AlgHom.ext fun r ↦ congr($hg r)
    · obtain ⟨k, hk⟩ := hbij.2 (g.restrictScalars A)
      have hk' (r : R) : k (f r) = g r := congr($hk r)
      exact ⟨{ (k : S →+* V) with commutes' := key k g hk' }, AlgHom.ext hk'⟩
  · refine (Function.bijective_iff_existsUnique _).mpr fun g ↦ ?_
    let : Algebra A' V := (g.comp (IsScalarTower.toAlgHom A A' R)).toRingHom.toAlgebra
    have : IsScalarTower A A' V :=
      .of_algebraMap_eq' (g.comp (IsScalarTower.toAlgHom A A' R)).comp_algebraMap.symm
    rw [IsScalarTower.algebraMap_apply A A' V] at ht
    have : IsAdicComplete (Ideal.span {algebraMap A' V (algebraMap A A' t)}) V := by
      rwa [← IsScalarTower.algebraMap_apply A A' V]
    -- The algebra structure of `V` over `A'` is the one for which `g` is `A'`-linear.
    let g' : R →ₐ[A'] V := { (g : R →+* V) with commutes' := fun _ ↦ rfl }
    obtain ⟨k, hk, huniq⟩ := (Function.bijective_iff_existsUnique _).mp (h V ht) g'
    have hk' (r : R) : k (f r) = g r := congr($hk r)
    refine ⟨k.restrictScalars A, AlgHom.ext hk', fun l hl ↦ ?_⟩
    have hl' (r : R) : l (f r) = g' r := congr($hl r)
    have := huniq { (l : S →+* V) with commutes' := key l g' hl' } (AlgHom.ext hl')
    exact AlgHom.ext fun s ↦ congr($this s)

end BaseRing

namespace IsArcEquivalence

/-- **Arc_t-equivalences are stable under base change.** If `R → S` is an arc_t-equivalence of
`A`-algebras, then so is `T → T ⊗[R] S` for every `R`-algebra `T`. -/
theorem tensorProduct [Algebra R S] [IsScalarTower A R S] [Algebra R T] [IsScalarTower A R T]
    (h : (IsScalarTower.toAlgHom A R S).IsArcEquivalence t) :
    (IsScalarTower.toAlgHom A T (T ⊗[R] S)).IsArcEquivalence t := by
  intro V _ _ _ _ _ _ _ ht
  refine (Function.bijective_iff_existsUnique _).mpr fun g ↦ ?_
  let : Algebra R V := (g.comp (IsScalarTower.toAlgHom A R T)).toRingHom.toAlgebra
  have : IsScalarTower A R V :=
    .of_algebraMap_eq' (g.comp (IsScalarTower.toAlgHom A R T)).comp_algebraMap.symm
  have hR (r : R) : g (algebraMap R T r) = algebraMap R V r := rfl
  obtain ⟨k, hk, huniq⟩ :=
    (Function.bijective_iff_existsUnique _).mp (h V ht) (IsScalarTower.toAlgHom A R V)
  let g' : T →ₐ[R] V := { (g : T →+* V) with commutes' := hR }
  let k' : S →ₐ[R] V := { (k : S →+* V) with commutes' := fun r ↦ congr($hk r) }
  -- `g'` and `k'` are `g` and `k` with another base ring.
  have hg' (x : T) : g' x = g x := rfl
  have hk' (s : S) : k' s = k s := rfl
  refine ⟨(Algebra.TensorProduct.lift g' k' fun _ _ ↦ Commute.all _ _).restrictScalars A,
    AlgHom.ext fun x ↦ ?_, fun l hl ↦ ?_⟩
  · simp [Algebra.TensorProduct.algebraMap_apply, hg']
  · have hlT (x : T) : l (x ⊗ₜ 1) = g x := congr($hl x)
    have hlS : l.comp (Algebra.TensorProduct.includeRight.restrictScalars A) = k :=
      huniq _ <| AlgHom.ext fun r ↦ by
        simp [← hR, ← hlT, Algebra.TensorProduct.tmul_one_eq_one_tmul]
    have hlS' (s : S) : l (1 ⊗ₜ s) = k s := congr($hlS s)
    refine AlgHom.ext fun z ↦ ?_
    induction z with
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | tmul x s =>
      have hxs : x ⊗ₜ[R] s = (x ⊗ₜ 1) * (1 ⊗ₜ s) := by simp
      rw [hxs, map_mul, map_mul, hlT, hlS']
      simp [hg', hk']

/-- An integral homomorphism of `A`-algebras which becomes bijective after inverting `t` is an
arc_t-equivalence. -/
theorem of_isIntegral_of_bijective_awayMap {f : R →ₐ[A] S} (hf : (f : R →+* S).IsIntegral)
    (h : Function.Bijective (Localization.awayMap (f : R →+* S) (algebraMap A R t))) :
    f.IsArcEquivalence t := by
  intro V _ _ _ _ _ _ _ ht
  refine (Function.bijective_iff_existsUnique _).mpr fun g ↦ ?_
  exact f.existsUnique_comp_eq_of_isIntegral_of_bijective_awayMap hf h g (by rwa [g.commutes])

/-- A surjective homomorphism of `A`-algebras whose kernel is `t`-power torsion is an
arc_t-equivalence. -/
theorem of_surjective {f : R →ₐ[A] S} (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → ∃ n : ℕ, t ^ n • x = 0) : f.IsArcEquivalence t := by
  refine of_isIntegral_of_bijective_awayMap ((f : R →+* S).isIntegral_of_surjective hf)
    ⟨Localization.awayMap_injective_iff.mpr fun x hx ↦ ?_,
      Localization.awayMap_surjective_iff.mpr fun y ↦ ?_⟩
  · simpa only [Algebra.smul_def, map_pow] using hker x hx
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, 0, by simp⟩

end IsArcEquivalence

/-- The quotient of an `A`-algebra by its `t`-power torsion is an arc_t-equivalence. -/
theorem isArcEquivalence_mkₐ_torsion' (R : Type u) [CommRing R] [Algebra A R] (t : A) :
    (Ideal.Quotient.mkₐ A
      (Submodule.torsion' R R (Submonoid.powers t) : Ideal R)).IsArcEquivalence t := by
  refine .of_surjective (Ideal.Quotient.mkₐ_surjective A _) fun x hx ↦ ?_
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_torsion'_iff] at hx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hx
  exact ⟨n, hn⟩

end AlgHom

/-- Let `B` be the localization of an `A`-algebra `R` away from `t`. The homomorphism from `R` to
an `R`-subalgebra of `B` whose elements are integral over `R` is an arc_t-equivalence. -/
theorem Subalgebra.isArcEquivalence_of_le_integralClosure {A : Type*} {R B : Type u} [CommRing A]
    [CommRing R] [CommRing B] [Algebra A R] [Algebra A B] [Algebra R B] [IsScalarTower A R B]
    {t : A} [IsLocalization.Away (algebraMap A R t) B] (C : Subalgebra R B)
    (hC : C ≤ integralClosure R B) :
    (IsScalarTower.toAlgHom A R C).IsArcEquivalence t := by
  let r := algebraMap A R t
  refine .of_isIntegral_of_bijective_awayMap
    (fun c ↦ (isIntegral_algHom_iff C.val Subtype.val_injective).mp (hC c.property))
    ⟨Localization.awayMap_injective_iff.mpr fun x hx ↦ ?_,
      Localization.awayMap_surjective_iff.mpr fun c ↦ ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (.powers r) B x).mp congr(C.val $hx)
    exact ⟨n, hn⟩
  · obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj r (c : B)
    exact ⟨x, n, Subtype.ext (by simpa [mul_comm] using hx.symm)⟩

namespace AlgHom

variable {A : Type*} {R S : Type u} [CommRing A] [CommRing R] [CommRing S] [Algebra A R]
  [Algebra A S] {t : A}

/-- The homomorphism from an `A`-algebra `R` to the integral closure of its image in the
localization `B = R[1/t]` is an arc_t-equivalence. -/
theorem isArcEquivalence_integralClosure (R B : Type u) [CommRing R] [CommRing B] [Algebra A R]
    [Algebra A B] [Algebra R B] [IsScalarTower A R B] (t : A)
    [IsLocalization.Away (algebraMap A R t) B] :
    (IsScalarTower.toAlgHom A R (integralClosure R B)).IsArcEquivalence t :=
  (integralClosure R B).isArcEquivalence_of_le_integralClosure le_rfl

/-- A homomorphism of `A`-algebras which induces a bijection of `t`-adic completions is an
arc_t-equivalence. -/
theorem IsArcEquivalence.of_bijective_adicCompletionMap {f : R →ₐ[A] S}
    (h : Function.Bijective (AdicCompletion.map (Ideal.span {t}) f.toLinearMap)) :
    f.IsArcEquivalence t := by
  intro V _ _ _ _ _ _ _ _
  have : IsAdicComplete (Ideal.span {t}) V := by
    rwa [← IsAdicComplete.map_algebraMap_iff (S := V), Ideal.map_span, Set.image_singleton]
  exact AdicCompletion.bijective_algHom_comp_of_map_bijective h

/-- The homomorphism from an `A`-algebra to its `t`-adic completion is an arc_t-equivalence. -/
theorem isArcEquivalence_adicCompletion (R : Type u) [CommRing R] [Algebra A R] (t : A) :
    (IsScalarTower.toAlgHom A R
      (AdicCompletion (Ideal.span {algebraMap A R t}) R)).IsArcEquivalence t := by
  let I := Ideal.span {algebraMap A R t}
  have hR : (Algebra.ofId R (AdicCompletion I R)).IsArcEquivalence (algebraMap A R t) := by
    have hof : (Algebra.ofId R (AdicCompletion I R)).toLinearMap = AdicCompletion.of I R :=
      LinearMap.ext fun x ↦ AdicCompletion.algebraMap_apply I x
    exact .of_bijective_adicCompletionMap
      (hof ▸ AdicCompletion.bijective_map_of (Submodule.fg_span_singleton _))
  exact (isArcEquivalence_restrictScalars_iff _).mpr hR

/-- Let `V` be a test ring for arc_t-equivalences. A homomorphism from `V` to an algebra in which
`t` is a unit, for example `V → V[1/t]`, is not an arc_t-equivalence: the identity of `V` does not
extend along it. -/
theorem not_isArcEquivalence_of_isUnit {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Ring.KrullDimLE 1 V] [IsAbsolutelyIntegrallyClosed V] [Algebra A V]
    [IsAdicComplete (Ideal.span {algebraMap A V t}) V] (f : V →ₐ[A] S)
    (ht : algebraMap A V t ≠ 0) (hS : IsUnit (algebraMap A S t)) : ¬ f.IsArcEquivalence t := by
  intro hf
  obtain ⟨g, -⟩ := (hf V ht).2 (AlgHom.id A V)
  have hV : IsUnit (algebraMap A V t) := by simpa using hS.map g
  have hV' : IsHausdorff (Ideal.span {algebraMap A V t}) V := inferInstance
  rw [Ideal.span_singleton_eq_top.mpr hV] at hV'
  exact not_subsingleton V hV'.subsingleton

end AlgHom
