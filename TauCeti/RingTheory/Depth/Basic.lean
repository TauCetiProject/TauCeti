/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Regular.Category
public import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
public import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.Regular.LinearMap
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Data.ENat.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.QuotSMulTop

/-!
# Basic depth of modules

Mathlib defines the depth `IsLocalRing.depth M` of a module over a local ring `R` through the
vanishing of `Ext (R ⧸ 𝔪) M`, and identifies it, for a finite nonzero module over a Noetherian local
ring, with the supremum of the lengths of `M`-regular sequences in `𝔪`. This file relates depth
to dimension, quotients by regular sequences, short exact sequences and modules of linear maps,
and, after localization, to associated primes. The short exact sequence bounds hold for
`Ideal.depth I` over any commutative ring. Invariance under ring isomorphisms and localization
presentations needs no finiteness hypotheses. The depth formulas for quotients by regular
elements and regular sequences need neither finiteness nor Noetherian hypotheses. The dimension
bounds still use a finite module over a Noetherian local ring.
The regular-sequence transfer lemmas for linear maps live in
`TauCeti.RingTheory.Regular.LinearMap`.

## Main results

* `Ideal.depth_self_le_depth_of_projective`: the depth along an ideal of a finite projective
  module is at least the depth of the ring along that ideal.
* `RingTheory.Sequence.IsRegular.mem_maximalIdeal`: over a local ring, every element of an
  `M`-regular sequence lies in the maximal ideal.
* `IsLocalRing.depth_le_supportDim`: the depth of a finite nonzero module over a Noetherian local
  ring is at most the dimension of its support (Stacks, Lemma 10.72.3 (00LK)), by the bound
  `RingTheory.Sequence.IsRegular.length_le_supportDim` from
  `TauCeti.RingTheory.KrullDimension.Regular`.
* `IsLocalRing.subsingleton_of_ringKrullDim_lt_depth`: consequently a finite module whose depth
  exceeds the dimension of the ring is zero.
* `IsLocalRing.maximalIdeal_ne_bot_of_depth_ne_zero`: a local ring of positive depth
  is not a field.
* `Ideal.depth_min_snd_trd_add_one_le_fst_of_exact`,
  `Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact`, and
  `Ideal.depth_min_fst_trd_le_snd_of_exact` (with `IsLocalRing.` specializations): the depth
  inequalities for short exact sequences of linear maps, across module universes. They are the
  linear-map forms of Mathlib's `ModuleCat.depth_min_snd_trd_add_one_le_fst_right`,
  `ModuleCat.depth_min_snd_fst_sub_one_le_trd_right` and
  `ModuleCat.depth_min_fst_trd_le_snd_right`, transported through
  `ModuleCat.shortComplexOfConj_shortExact`.
* `IsLocalRing.depth_min_depth_ker_sub_one_le_depth_range`: the image of a linear map has depth at
  least the minimum of the depth of the source and the depth of the kernel minus one.
* `ModuleCat.depth_trd_add_one_le_fst_of_comp_mk₀_eq_zero`: for a short exact sequence
  `0 → X₁ → X₂ → X₃ → 0` whose first map induces zero on `Ext N - n` for every `n`, the depth
  of `X₁` is at least one more than that of `X₃`. This sharpens Mathlib's
  `ModuleCat.depth_min_snd_trd_add_one_le_fst_right`.
* `ModuleCat.depth_le_depth_of_support_subset`: for finite modules `N` and `M` over a Noetherian
  ring with `Supp N ⊆ V(I)`, `I.depth M ≤ N.depth M`.
* `IsLocalRing.depth_prod` and `IsLocalRing.depth_eq_depth_self_of_free`: the depth of a product
  is the minimum of the depths, so a nonzero finite free module has the depth of the ring.
* `IsLocalRing.depth_add_one_le_depth_ker`: for a short exact sequence `0 → K → F → M → 0`
  with `K` finite free and `K ⊆ 𝔪 F`, `depth M + 1 ≤ depth K`.
* `IsLocalRing.depth_quotSMulTop_succ_eq_depth`: dividing a module by an `M`-regular element
  of the maximal ideal lowers the depth by exactly one.
* `IsLocalRing.depth_quotSMulTop_eq_of_surjective` and
  `IsLocalRing.depth_eq_add_one_of_surjective`: the same statements for a module `Q` presented as
  the target of a surjection with kernel `x M`.
* `IsLocalRing.depth_add_length_eq_depth_of_isRegular`: dividing a module by an `M`-regular
  sequence `r₁, …, rₙ` lowers the depth by exactly `n`.
* `IsLocalRing.depth_eq_depth_of_surjective`: along a surjective homomorphism of local rings
  `R → T` with `T` Noetherian, a finite `T`-module has the same depth over `R` as over `T`;
  `ModuleCat.depth_restrictScalars_of_surjective` states this using
  `ModuleCat.restrictScalars`.
* `IsLocalRing.depth_eq_depth_of_bijective`: restriction along an isomorphism of local rings
  preserves depth, without finiteness or Noetherian hypotheses.
* `RingEquiv.depth_self_eq`: isomorphic local rings have the same depth over
  themselves.
* `IsLocalRing.depth_hom_ge`: depth at least one or two passes from the target
  module to the module of linear maps (Stacks, Lemma 15.24.10 (0AV5)).
* `IsLocalRing.mem_span_singleton_of_forall_mul_mem_of_two_le_depth`: in a local ring
  of depth at least two, `𝔪 c ⊆ (b)` for a nonzerodivisor `b` forces `c ∈ (b)`, so the maximal
  ideal is not an associated prime of `R ⧸ (b)`.
* `IsLocalRing.mem_range_algebraMap_of_two_le_depth`: in a Noetherian local ring of depth at
  least two, an element of the total ring of fractions lying in `R_p` for every prime `p ≠ 𝔪`
  lies in `R`.
* `IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime`: the depth of a finite module
  is at most `dim (R ⧸ p)` for every associated prime `p` of the module (Matsumura, Theorem 17.2).
* `IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap` and
  `Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes`: the depth vanishes exactly when
  the residue field maps nontrivially to the module, that is, when the maximal ideal is an
  associated prime (for the latter, the maximal ideal is assumed finitely generated).
* `IsLocalRing.exists_isSMulRegular_of_depth_ne_zero`: over a Noetherian local ring, a finite
  module of nonzero depth has a regular element in the maximal ideal.
* `Ideal.depth_localizedModule_self`: the module localization `LocalizedModule p.primeCompl R`
  has the depth of the local ring `R_p`.
* `Ideal.FG.depth_localizedModule_eq_zero_iff` and `Ideal.FG.one_le_depth_localizedModule_iff`:
  for a finitely generated prime `p`, `M_p` has depth zero exactly when `p` is an associated prime
  of `M`, and `M_p` has depth at least one exactly when `p` is not an associated prime of `M`.
  This combines `Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes` with
  `LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule` from
  `TauCeti.RingTheory.Ideal.AssociatedPrime.Localization`.
* `TauCeti.depth_localizedModule_quotSMulTop_add_one`: dividing a module by an `M`-regular
  element of a prime `p` lowers the depth of the localization at `p` by exactly one.
* `TauCeti.depth_localization_quotient_span_singleton_add_one`: for a nonzerodivisor `b` of a
  Noetherian ring `R`, the local rings of `R ⧸ (b)` have depth one less than those of `R`.
* `Ideal.depth_le_depth_localizedModule_add_ringKrullDim_quotient`: localization at a
  prime `p` lowers depth by at most the dimension of `R ⧸ p`.
* `Ideal.depth_le_depth_add_ringKrullDim_quotient_of_isLocalizedModule`: the same bound
  for any presentation of the localized ring and module.

The two quotient-depth results, together with Mathlib's
`Module.supportDim_add_length_eq_supportDim_of_isRegular`, make Cohen–Macaulayness stable under
quotients by regular sequences.
-/

public section

universe u v w t

open IsLocalRing RingTheory.Sequence Pointwise

/-- Over a local ring, every element of an `M`-regular sequence lies in the maximal ideal. -/
theorem RingTheory.Sequence.IsRegular.mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {rs : List R} (reg : IsRegular M rs) {r : R}
    (hr : r ∈ rs) : r ∈ maximalIdeal R := by
  by_contra h
  refine reg.top_ne_smul ?_
  rw [Ideal.eq_top_of_isUnit_mem (Ideal.ofList rs) (Ideal.subset_span hr)
    (notMem_maximalIdeal.1 h), Submodule.top_smul]

namespace ModuleCat

open CategoryTheory Abelian

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0` whose first map induces the zero map
`Ext N X₁ n → Ext N X₂ n` for every `n`, the depth of `X₁` with respect to `N` is at least one
more than that of `X₃`: the connecting maps `Ext N X₃ n → Ext N X₁ (n + 1)` are surjective. -/
theorem depth_trd_add_one_le_fst_of_comp_mk₀_eq_zero (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (h : ∀ (n : ℕ) (x : Ext N S.X₁ n), x.comp (Ext.mk₀ S.f) (add_zero n) = 0) :
    N.depth S.X₃ + 1 ≤ N.depth S.X₁ := by
  apply le_sSup
  intro i hi
  match i with
  | 0 =>
    -- `Hom (N, X₁) → Hom (N, X₂)` is injective, and zero by assumption.
    exact ⟨fun x y ↦ Ext.postcomp_mk₀_injective_of_mono N S.f (hf := hS.mono_f)
      ((h 0 x).trans (h 0 y).symm)⟩
  | i + 1 =>
    have hi' : (i : ℕ∞) < N.depth S.X₃ := by simpa using hi
    have := subsingleton_ext_of_lt_depth hi'
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ N hS x (h _ x) rfl
    obtain ⟨y₃, rfl⟩ := Ext.covariant_sequence_exact₁ N hS y (h _ y) rfl
    rw [Subsingleton.elim x₃ y₃]

/-- For finite modules `N` and `M` over a Noetherian ring with `N` supported in `V(I)`, the depth
of `M` with respect to `I` is at most the depth `N.depth M`: `Ext N M i` vanishes for every
`i < I.depth M`. Unlike `ModuleCat.depth_eq_depth_of_support_eq`, this needs neither `N ≠ 0` nor
`I M ≠ M`. The proof uses the Rees theorem `ModuleCat.exists_isRegular_tfae` (Matsumura,
*Commutative Algebra*, Theorem 28). -/
theorem depth_le_depth_of_support_subset [IsNoetherianRing R] (I : Ideal R) (N M : ModuleCat.{v} R)
    [Module.Finite R N] [Module.Finite R M]
    (hsupp : Module.support R N ⊆ PrimeSpectrum.zeroLocus I) : I.depth M ≤ N.depth M := by
  have hrad : I ≤ (Module.annihilator R N).radical := by
    rwa [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at hsupp
  -- If the annihilators are comaximal, every `Ext N M i` vanishes.
  by_cases h : Module.annihilator R N ⊔ Module.annihilator R M = ⊤
  · rw [(depth_eq_top_iff N M).2 fun i ↦ Ext.subsingleton_of_annihilator_sup_eq_top h i]
    exact le_top
  -- Otherwise `N ≠ 0` and `I M ≠ M`, the setting of the Rees theorem.
  have : Nontrivial N := not_subsingleton_iff_nontrivial.1 fun hN ↦
    h (by simp [Module.annihilator_eq_top_iff.2 hN])
  have hI : I • (⊤ : Submodule R M) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun hI ↦ h (Ideal.radical_eq_top.1 (top_le_iff.1 ?_))
    rw [← (Ideal.smul_top_eq_top_iff_sup_annihilator_eq_top I).1 hI]
    exact sup_le (hrad.trans (Ideal.radical_mono le_sup_left))
      (le_sup_right.trans Ideal.le_radical)
  rw [depth]
  refine le_sSup fun i hi ↦ ?_
  have rees := (exists_isRegular_tfae I (i + 1) M hI).out 1 2
  refine rees.2 (fun j hj ↦ ?_) N ‹_› ‹_› hsupp i (Nat.lt_add_one i)
  exact subsingleton_ext_of_lt_depth ((Nat.cast_le.2 (Nat.lt_add_one_iff.1 hj)).trans_lt hi)

end ModuleCat

namespace Ideal

section Exact

variable {R : Type u} [CommRing R] (I : Ideal R)
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

private theorem depth_bounds_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    (Ideal.depth.{w, u} I (ModuleCat.of R N) ⊓ (Ideal.depth.{t, u} I (ModuleCat.of R Q) + 1) ≤
      Ideal.depth.{v, u} I (ModuleCat.of R M)) ∧
    (Ideal.depth.{w, u} I (ModuleCat.of R N) ⊓ (Ideal.depth.{v, u} I (ModuleCat.of R M) - 1) ≤
      Ideal.depth.{t, u} I (ModuleCat.of R Q)) ∧
    (Ideal.depth.{v, u} I (ModuleCat.of R M) ⊓ Ideal.depth.{t, u} I (ModuleCat.of R Q) ≤
      Ideal.depth.{w, u} I (ModuleCat.of R N)) := by
  let sourceEquiv : ULift.{max u v w t} M ≃ₗ[R] M := ULift.moduleEquiv
  let middleEquiv : ULift.{max u v w t} N ≃ₗ[R] N := ULift.moduleEquiv
  let targetEquiv : ULift.{max u v w t} Q ≃ₗ[R] Q := ULift.moduleEquiv
  have shortExact := ModuleCat.shortComplexOfConj_shortExact sourceEquiv middleEquiv
    targetEquiv first second exactness injective surjective
  have lower := ModuleCat.depth_min_snd_trd_add_one_le_fst_right
    (ModuleCat.of R (Shrink.{max u v w t} (R ⧸ I))) _ shortExact
  have upper := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{max u v w t} (R ⧸ I))) _ shortExact
  have middle := ModuleCat.depth_min_fst_trd_le_snd_right
    (ModuleCat.of R (Shrink.{max u v w t} (R ⧸ I))) _ shortExact
  have bounds :
      (Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} N)) ⊓
        (Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} Q)) + 1) ≤
        Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} M))) ∧
      (Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} N)) ⊓
        (Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} M)) - 1) ≤
        Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} Q))) ∧
      (Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} M)) ⊓
        Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} Q)) ≤
        Ideal.depth.{max u v w t, u} I (ModuleCat.of R (ULift.{max u v w t} N))) := by
    -- `Ideal.depth` is `ModuleCat.depth` from the shrunk residue module. After unfolding, the
    -- goal is `lower`, `upper`, `middle` up to the projections `S.X₁`, `S.X₂`, `S.X₃` of the
    -- explicit short complex, which `exact` unfolds.
    simp only [Ideal.depth]
    exact ⟨lower, upper, middle⟩
  rwa [Ideal.depth_eq_of_linearEquiv I sourceEquiv, Ideal.depth_eq_of_linearEquiv I middleEquiv,
    Ideal.depth_eq_of_linearEquiv I targetEquiv] at bounds

/-- For a short exact sequence of linear maps, the source depth with respect to an ideal is at
least the minimum of the middle depth and one plus the target depth. The modules may lie in
different universes. -/
@[stacks 00LX "(3), for linear maps in different universes"]
theorem depth_min_snd_trd_add_one_le_fst_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    Ideal.depth.{w, u} I (ModuleCat.of R N) ⊓ (Ideal.depth.{t, u} I (ModuleCat.of R Q) + 1) ≤
      Ideal.depth.{v, u} I (ModuleCat.of R M) :=
  (depth_bounds_of_exact I first second exactness injective surjective).1

/-- For a short exact sequence of linear maps, the target depth with respect to an ideal is at
least the minimum of the middle depth and the source depth minus one. The modules may lie in
different universes. -/
@[stacks 00LX "(2), for linear maps in different universes"]
theorem depth_min_snd_fst_sub_one_le_trd_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    Ideal.depth.{w, u} I (ModuleCat.of R N) ⊓ (Ideal.depth.{v, u} I (ModuleCat.of R M) - 1) ≤
      Ideal.depth.{t, u} I (ModuleCat.of R Q) :=
  (depth_bounds_of_exact I first second exactness injective surjective).2.1

/-- For a short exact sequence of linear maps, the middle depth with respect to an ideal is at
least the minimum of the source and target depths. The modules may lie in different universes. -/
@[stacks 00LX "(1), for linear maps in different universes"]
theorem depth_min_fst_trd_le_snd_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    Ideal.depth.{v, u} I (ModuleCat.of R M) ⊓ Ideal.depth.{t, u} I (ModuleCat.of R Q) ≤
      Ideal.depth.{w, u} I (ModuleCat.of R N) :=
  (depth_bounds_of_exact I first second exactness injective surjective).2.2

end Exact

/-- A finitely generated projective module has depth along `I` at least that of the ring. -/
theorem depth_self_le_depth_of_projective {R : Type u} [CommRing R] [Small.{v} R]
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    I.depth (ModuleCat.of R R) ≤ I.depth (ModuleCat.of R M) := by
  rw [← I.depth_shrink]
  have : TauCeti.Module.IsGenerator R (ModuleCat.of R (Shrink.{v} R)) :=
    TauCeti.Module.IsGenerator.of_linearEquiv (Shrink.linearEquiv R R)
  -- Transfer Ext vanishing below the depth of the shrunk regular module.
  simp only [Ideal.depth]
  conv_rhs => rw [ModuleCat.depth]
  apply le_sSup
  intro i hi
  exact TauCeti.subsingleton_ext_of_subsingleton_ext_generator
    (ModuleCat.subsingleton_ext_of_lt_depth hi)

end Ideal

namespace IsLocalRing

section Exact

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

/-- Local-ring form of `Ideal.depth_min_snd_trd_add_one_le_fst_of_exact`. -/
@[stacks 00LX "(3), for linear maps in different universes"]
theorem depth_min_snd_trd_add_one_le_fst_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    depth (ModuleCat.of R N) ⊓ (depth (ModuleCat.of R Q) + 1) ≤
      depth (ModuleCat.of R M) :=
  Ideal.depth_min_snd_trd_add_one_le_fst_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective
    surjective

/-- Local-ring form of `Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact`. -/
@[stacks 00LX "(2), for linear maps in different universes"]
theorem depth_min_snd_fst_sub_one_le_trd_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    depth (ModuleCat.of R N) ⊓ (depth (ModuleCat.of R M) - 1) ≤
      depth (ModuleCat.of R Q) :=
  Ideal.depth_min_snd_fst_sub_one_le_trd_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective
    surjective

/-- Local-ring form of `Ideal.depth_min_fst_trd_le_snd_of_exact`. -/
@[stacks 00LX "(1), for linear maps in different universes"]
theorem depth_min_fst_trd_le_snd_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second) :
    depth (ModuleCat.of R M) ⊓ depth (ModuleCat.of R Q) ≤
      depth (ModuleCat.of R N) :=
  Ideal.depth_min_fst_trd_le_snd_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective
    surjective

omit [Small.{t} R] in
/-- The image of a linear map has depth at least the minimum of the depth of the source and the
depth of the kernel minus one. This is the depth bound for the short exact sequence
`0 → ker f → M → range f → 0`. -/
theorem depth_min_depth_ker_sub_one_le_depth_range (f : M →ₗ[R] N) :
    depth (ModuleCat.of R M) ⊓ (depth (ModuleCat.of R (LinearMap.ker f)) - 1) ≤
      depth (ModuleCat.of R (LinearMap.range f)) :=
  depth_min_snd_fst_sub_one_le_trd_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
    (Submodule.injective_subtype _) f.surjective_rangeRestrict

end Exact

/-- The maximal ideal annihilates the shrunk residue field used to compute depth via `Ext`. -/
private theorem maximalIdeal_le_annihilator_shrink_residueField {R : Type u} [CommRing R]
    [IsLocalRing R] [Small.{v} R] :
    maximalIdeal R ≤ Module.annihilator R (Shrink.{v} (R ⧸ maximalIdeal R)) := by
  rw [(Shrink.linearEquiv R _).annihilator_eq, Ideal.annihilator_quotient]

section Free

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]

/-- The depth of a product of two modules over a local ring is the minimum of their depths. -/
@[simp]
theorem depth_prod (M N : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    depth (ModuleCat.of R (M × N)) = depth (ModuleCat.of R M) ⊓ depth (ModuleCat.of R N) := by
  have hM := depth_min_snd_trd_add_one_le_fst_of_exact (LinearMap.inl R M N)
    (LinearMap.snd R M N) Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective
  have hN := depth_min_snd_trd_add_one_le_fst_of_exact (LinearMap.inr R M N)
    (LinearMap.fst R M N) Function.Exact.inr_fst LinearMap.inr_injective LinearMap.fst_surjective
  exact le_antisymm (le_inf (ENat.le_of_inf_le_of_inf_le hM hN) (ENat.le_of_inf_le_of_inf_le hN hM))
    (depth_min_fst_trd_le_snd_of_exact (LinearMap.inl R M N) (LinearMap.snd R M N)
      Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective)

/-- A nonzero finite free module over a local ring has the same depth as the ring. -/
theorem depth_eq_depth_self_of_free (M : Type v) [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] [Nontrivial M] :
    depth (ModuleCat.of R M) = depth (ModuleCat.of R R) := by
  have key (k : ℕ) (hk : 0 < k) :
      depth (ModuleCat.of R (Fin k → R)) = depth (ModuleCat.of R R) := by
    induction k, hk using Nat.le_induction with
    | base => exact depth_eq_of_linearEquiv (LinearEquiv.funUnique (Fin 1) R R)
    | succ k hk ih =>
      rw [← depth_eq_of_linearEquiv (Fin.consLinearEquiv R fun _ : Fin (k + 1) ↦ R), depth_prod,
        ih, inf_idem]
  let b := Module.Free.chooseBasis R M
  have := b.index_nonempty
  rw [depth_eq_of_linearEquiv (b.equivFun.trans
    (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)), key _ Fintype.card_pos]

open CategoryTheory Abelian in
/-- If `g : F →ₗ[R] M` is surjective and its kernel `K` is finite free and contained in
`𝔪 F`, then `depth M + 1 ≤ depth K`. -/
theorem depth_add_one_le_depth_ker {F M : Type v} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] {g : F →ₗ[R] M} (hg : Function.Surjective g)
    [Module.Free R (LinearMap.ker g)] [Module.Finite R (LinearMap.ker g)]
    (hker : LinearMap.ker g ≤ maximalIdeal R • ⊤) :
    depth (ModuleCat.of R M) + 1 ≤ depth (ModuleCat.of R (LinearMap.ker g)) := by
  have hrange : LinearMap.range (LinearMap.ker g).subtype ≤ maximalIdeal R • ⊤ := by
    rwa [Submodule.range_subtype]
  have key (n : ℕ) (x : Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)))
      (ModuleCat.of R (LinearMap.ker g)) n) :
      x.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.ker g).subtype)) (add_zero n) = 0 :=
    Ext.comp_mk₀_eq_zero_of_range_le_smul_top
      maximalIdeal_le_annihilator_shrink_residueField _ hrange x
  have h := ModuleCat.depth_trd_add_one_le_fst_of_comp_mk₀_eq_zero
    (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (LinearMap.shortExact_shortComplexKer hg) key
  unfold IsLocalRing.depth Ideal.depth
  exact h

end Free

section LengthLe

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The length of an `M`-regular sequence is at most `dim (R ⧸ p)` for every associated prime `p`
of `M`. -/
private theorem length_le_ringKrullDim_quotient_of_isRegular [IsNoetherianRing R]
    [Module.Finite R M] {rs : List R} (reg : IsRegular M rs) {p : Ideal R}
    (hp : IsAssociatedPrime p M) : (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs generalizing M p with
  | nil =>
    have := hp.isPrime
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons x rs ih =>
    obtain ⟨hx, hrs⟩ := (isRegular_cons_iff M x rs).1 reg
    -- `p` lies in an associated prime `q` of `M ⧸ x M`. As `x` kills `M ⧸ x M` but is
    -- `M`-regular, `x ∈ q ∖ p`, so `dim (R ⧸ q) + 1 ≤ dim (R ⧸ p)`.
    obtain ⟨q, hq, hpq⟩ := hp.exists_le_isAssociatedPrime_quotSMulTop hx
      (maximalIdeal_le_jacobson _ (reg.mem_maximalIdeal List.mem_cons_self))
    have hxq : x ∈ q := hq.annihilator_le <| by
      rw [Submodule.annihilator_top]
      exact QuotSMulTop.mem_annihilator M x
    have hxp : x ∉ p := fun hxp ↦ by
      have hmem : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hp hxp
      rw [biUnion_associatedPrimes_eq_compl_regular R M] at hmem
      exact hmem hx
    have := hp.isPrime
    calc ((x :: rs).length : WithBot ℕ∞) = rs.length + 1 := by simp
      _ ≤ ringKrullDim (R ⧸ q) + 1 := by gcongr; exact ih hrs hq
      _ ≤ ringKrullDim (R ⧸ p) := TauCeti.ringKrullDim_quotient_add_one_le_of_lt <|
        lt_of_le_of_ne hpq fun h ↦ hxp (h ▸ hxq)

end LengthLe

section LocalDepth

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- The depth of a finite nonzero module `M` over a Noetherian local ring is at most the dimension
of its support. Stacks, Lemma 10.72.3 (00LK). -/
@[stacks 00LK]
theorem depth_le_supportDim [IsNoetherianRing R] [Module.Finite R M] [Nontrivial M] :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ Module.supportDim R M := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
  rw [← hd, WithBot.coe_le_coe, depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, -, rfl⟩
  exact WithBot.coe_le_coe.1 (hd ▸ reg.length_le_supportDim)

/-- A finite module over a Noetherian local ring whose depth exceeds the dimension of the ring is
zero. -/
theorem subsingleton_of_ringKrullDim_lt_depth [IsNoetherianRing R] [Module.Finite R M]
    (h : ringKrullDim R < depth (ModuleCat.of R M)) : Subsingleton M := by
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  exact (depth_le_supportDim.trans (Module.supportDim_le_ringKrullDim R M)).not_gt h

/-- The depth of a module over a local ring is zero exactly when there is a nonzero linear map to
it from the residue field `R ⧸ 𝔪`. This is Mathlib's
`ModuleCat.depth_eq_zero_iff_nontrivial_linearMap` with the universe-adjusting `Shrink` in the
definition of `IsLocalRing.depth` removed. -/
theorem depth_eq_zero_iff_nontrivial_linearMap :
    depth (ModuleCat.of R M) = 0 ↔ Nontrivial (R ⧸ maximalIdeal R →ₗ[R] M) := by
  rw [depth, Ideal.depth, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap]
  exact ((Shrink.linearEquiv R (R ⧸ maximalIdeal R)).arrowCongr
    (LinearEquiv.refl R M)).nontrivial_congr

/-- A local ring of positive depth is not a field: its maximal ideal is nonzero. No Noetherian
hypothesis is needed. -/
theorem maximalIdeal_ne_bot_of_depth_ne_zero {R : Type u} [CommRing R] [IsLocalRing R]
    (h : depth (ModuleCat.of R R) ≠ 0) : maximalIdeal R ≠ ⊥ := by
  intro hbot
  refine h (depth_eq_zero_iff_nontrivial_linearMap.2
    ⟨⟨(Submodule.quotEquivOfEqBot _ hbot).toLinearMap, 0, fun h0 ↦ ?_⟩⟩)
  have := LinearMap.congr_fun h0 (Submodule.Quotient.mk 1)
  simp at this

/-- Dividing a module `M` by an `M`-regular element `x` lowers the depth by at most one. No
finiteness or Noetherian hypothesis is needed. -/
theorem depth_le_depth_quotSMulTop_succ {x : R} (reg : IsSMulRegular M x) :
    depth (ModuleCat.of R M) ≤ depth (ModuleCat.of R (QuotSMulTop x M)) + 1 := by
  have h := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) _
    (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg)
  -- The long exact `Ext` sequence of `0 → M → M → M ⧸ x M → 0`; unfolding `smulShortComplex`
  -- exposes its three objects.
  simp only [ModuleCat.smulShortComplex] at h
  rw [min_eq_right tsub_le_self] at h
  exact tsub_le_iff_right.1 h

open CategoryTheory Abelian in
/-- Dividing a module `M` by an `M`-regular element `x` in the maximal ideal lowers the depth
by exactly one, with no finiteness or Noetherian hypotheses. -/
theorem depth_quotSMulTop_succ_eq_depth {x : R} (reg : IsSMulRegular M x)
    (hx : x ∈ maximalIdeal R) :
    depth (ModuleCat.of R (QuotSMulTop x M)) + 1 = depth (ModuleCat.of R M) := by
  refine le_antisymm ?_ (depth_le_depth_quotSMulTop_succ reg)
  have key (n : ℕ) (e : Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R)))
      (ModuleCat.of R M) n) : e.comp (Ext.mk₀ ((ModuleCat.of R M).smulShortComplex x).f)
        (add_zero n) = 0 := by
    rw [ModuleCat.smulShortComplex_f_eq_smul_id, ← Ext.smul_eq_comp_mk₀]
    exact Ext.smul_eq_zero_of_mem_annihilator_left
      (maximalIdeal_le_annihilator_shrink_residueField hx) e
  exact ModuleCat.depth_trd_add_one_le_fst_of_comp_mk₀_eq_zero _
    (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg) key

/-- If `g : M → Q` is a surjective linear map with kernel `x M`, then `M ⧸ x M` and `Q` have the
same depth. -/
theorem depth_quotSMulTop_eq_of_surjective {Q : Type v} [AddCommGroup Q] [Module R Q] {x : R}
    (g : M →ₗ[R] Q) (hg : Function.Surjective g) (hker : LinearMap.ker g = x • ⊤) :
    depth (ModuleCat.of R (QuotSMulTop x M)) = depth (ModuleCat.of R Q) :=
  depth_eq_of_linearEquiv <| (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (g.quotKerEquivOfSurjective hg)

/-- Let `x` in the maximal ideal be regular on `M` and let `g : M → Q` be a surjective
linear map with kernel `x M`. Then the depth of `M` is one more than the depth of `Q`.
This is `IsLocalRing.depth_quotSMulTop_succ_eq_depth` with the quotient replaced by an
isomorphic module. -/
theorem depth_eq_add_one_of_surjective {Q : Type v}
    [AddCommGroup Q] [Module R Q] {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x)
    (g : M →ₗ[R] Q) (hg : Function.Surjective g) (hker : LinearMap.ker g = x • ⊤) :
    depth (ModuleCat.of R M) = depth (ModuleCat.of R Q) + 1 := by
  rw [← depth_quotSMulTop_eq_of_surjective g hg hker, depth_quotSMulTop_succ_eq_depth reg hx]

/-- Over a local ring, dividing `M` by an `M`-regular sequence `r₁, …, rₙ` lowers the depth
by exactly `n`. -/
theorem depth_add_length_eq_depth_of_isRegular
    (rs : List R) (reg : IsRegular M rs) :
    depth (ModuleCat.of R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))) + rs.length =
      depth (ModuleCat.of R M) := by
  induction rs generalizing M with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact depth_eq_of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp))
  | cons x rs ih =>
    obtain ⟨hx, hrs⟩ := (isRegular_cons_iff M x rs).1 reg
    rw [depth_eq_of_linearEquiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      ← depth_quotSMulTop_succ_eq_depth hx (reg.mem_maximalIdeal List.mem_cons_self), ← ih hrs,
      List.length_cons, Nat.cast_succ, add_assoc]

/-- The depth of a finite module `M` over a Noetherian local ring is at most `dim (R ⧸ p)` for
every associated prime `p` of `M`. H. Matsumura, *Commutative Ring Theory*, Theorem 17.2. -/
theorem depth_le_ringKrullDim_quotient_of_isAssociatedPrime [IsNoetherianRing R]
    [Module.Finite R M] {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have : Nontrivial M :=
    not_subsingleton_iff_nontrivial.1 fun _ ↦ not_isAssociatedPrime_of_subsingleton hp
  have := hp.isPrime
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 <|
    ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p))
  rw [← hd, WithBot.coe_le_coe, depth_eq_sSup_length_isRegular]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, -, rfl⟩
  exact WithBot.coe_le_coe.1 (hd ▸ length_le_ringKrullDim_quotient_of_isRegular reg hp)

/-- The depth of a module over a local ring with finitely generated maximal ideal (for instance a
Noetherian local ring) is zero exactly when the maximal ideal is an associated prime of the module,
that is, when some nonzero element is killed by the maximal ideal. -/
theorem _root_.Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes
    (h𝔪 : (maximalIdeal R).FG) :
    depth (ModuleCat.of R M) = 0 ↔ maximalIdeal R ∈ associatedPrimes R M := by
  rw [depth_eq_zero_iff_nontrivial_linearMap, AssociatedPrimes.mem_iff,
    h𝔪.isAssociatedPrime_iff_nontrivial_linearMap]

/-- Over a Noetherian local ring, a finite module of nonzero depth has a regular element in the
maximal ideal. -/
theorem exists_isSMulRegular_of_depth_ne_zero [IsNoetherianRing R] [Module.Finite R M]
    (h : depth (ModuleCat.of R M) ≠ 0) : ∃ a ∈ maximalIdeal R, IsSMulRegular M a := by
  refine (maximalIdeal R).exists_mem_isSMulRegular_iff.2 fun p hp hle ↦ h ?_
  rw [Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (IsNoetherian.noetherian _),
    (maximalIdeal.isMaximal R).eq_of_le hp.isPrime.ne_top hle]
  exact hp

/-- Over a Noetherian local ring, depth at least `n ≤ 2` passes from a finite target module
to the module of linear maps from a finite module. Stacks, Lemma 15.24.10 (0AV5). -/
@[stacks 0AV5]
theorem depth_hom_ge {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Small.{v} R] {M N : Type v} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Finite R M] [Module.Finite R N]
    {bound : ℕ} (bound_le_two : bound ≤ 2)
    (depth_bound : (bound : ℕ∞) ≤ depth (ModuleCat.of R N)) :
    (bound : ℕ∞) ≤ depth (ModuleCat.of R (M →ₗ[R] N)) := by
  classical
  cases subsingleton_or_nontrivial N
  · rw [depth_eq_top_of_subsingleton]
    exact le_top
  cases subsingleton_or_nontrivial (M →ₗ[R] N)
  · rw [depth_eq_top_of_subsingleton]
    exact le_top
  cases bound with
  | zero => exact zero_le
  | succ predecessor =>
    rw [depth_eq_sSup_length_isRegular] at depth_bound ⊢
    have strict := lt_of_lt_of_le
      (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self predecessor)) depth_bound
    obtain ⟨_, ⟨scalars, regular, membership, rfl⟩, strict⟩ := lt_sSup_iff.mp strict
    have length : predecessor + 1 ≤ scalars.length :=
      Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp strict)
    have prefixRegular : IsWeaklyRegular N (scalars.take (predecessor + 1)) :=
      ((isWeaklyRegular_append_iff N _ (scalars.drop (predecessor + 1))).1
        (by simpa only [List.take_append_drop] using regular.toIsWeaklyRegular)).1
    have prefixMembership : ∀ scalar ∈ scalars.take (predecessor + 1),
        scalar ∈ maximalIdeal R :=
      fun scalar member ↦ membership scalar (List.mem_of_mem_take member)
    have homRegular : IsRegular (M →ₗ[R] N) (scalars.take (predecessor + 1)) :=
      (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal prefixMembership).2
        (prefixRegular.linearMap (by simpa [List.length_take, Nat.min_eq_left length]
          using bound_le_two))
    exact le_sSup ⟨scalars.take (predecessor + 1), homRegular, prefixMembership,
      by simp [List.length_take, Nat.min_eq_left length]⟩

/-- A module over a local ring has depth zero if and only if it has a nonzero element
annihilated by the maximal ideal. -/
theorem depth_eq_zero_iff_exists_smul_eq_zero :
    depth (ModuleCat.of R M) = 0 ↔ ∃ m : M, m ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • m = 0 := by
  rw [depth_eq_zero_iff_nontrivial_linearMap, nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (Submodule.Quotient.mk 1), ?_, fun r hr ↦ ?_⟩
    · intro hm
      apply hf
      apply LinearMap.ext
      intro z
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have ha : Submodule.Quotient.mk a = a • (Submodule.Quotient.mk 1 : R ⧸ maximalIdeal R) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [ha, map_smul, hm, smul_zero, LinearMap.zero_apply]
    · have hsmul : r • (Submodule.Quotient.mk 1 : R ⧸ maximalIdeal R) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        exact (Submodule.Quotient.mk_eq_zero (maximalIdeal R)).2 hr
      rw [← map_smul, hsmul, map_zero]
  · rintro ⟨m, hm, hann⟩
    let f : R ⧸ maximalIdeal R →ₗ[R] M := (maximalIdeal R).liftQ
      (LinearMap.toSpanSingleton R M m) fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hann r hr
    refine ⟨f, fun hf ↦ hm ?_⟩
    simpa only [f, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.zero_apply] using LinearMap.congr_fun hf (Submodule.Quotient.mk 1)

/-- Restricting a finite module along a surjective homomorphism of local rings preserves depth
when the target is Noetherian, even if the source is not. -/
theorem depth_eq_depth_of_surjective {T : Type*} [CommRing T] [IsLocalRing T]
    [IsNoetherianRing T] [Algebra R T] [Small.{v} T] [Module T M] [IsScalarTower R T M]
    [Module.Finite T M] (hsurj : Function.Surjective (algebraMap R T)) :
    depth (ModuleCat.of R M) = depth (ModuleCat.of T M) := by
  have : IsLocalHom (algebraMap R T) := .of_surjective _ hsurj
  have hmem (x : R) : algebraMap R T x ∈ maximalIdeal T ↔ x ∈ maximalIdeal R := by
    rw [← Ideal.mem_comap, maximalIdeal_comap]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    have hzero : depth (ModuleCat.of R M) = 0 ↔ depth (ModuleCat.of T M) = 0 := by
      rw [depth_eq_zero_iff_exists_smul_eq_zero, depth_eq_zero_iff_exists_smul_eq_zero]
      refine exists_congr fun m ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · intro h y hy
        obtain ⟨x, rfl⟩ := hsurj y
        simpa only [algebraMap_smul] using h x ((hmem x).1 hy)
      · intro h x hx
        simpa only [algebraMap_smul] using h _ ((hmem x).2 hx)
    by_cases hz : depth (ModuleCat.of T M) = 0
    · simp [hz, hzero.2 hz]
    obtain ⟨y, hy, regT⟩ := exists_isSMulRegular_of_depth_ne_zero hz
    obtain ⟨x, rfl⟩ := hsurj y
    have regR : IsSMulRegular M x := fun a b hab ↦ regT (by simpa only [algebraMap_smul] using hab)
    have hquot : x • (⊤ : Submodule R M) =
        (algebraMap R T x • (⊤ : Submodule T M)).restrictScalars R := by
      ext z
      simp [Submodule.mem_smul_pointwise_iff_exists]
    let e : QuotSMulTop x M ≃ₗ[R] QuotSMulTop (algebraMap R T x) M :=
      Submodule.quotEquivOfEq _ _ hquot ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv R _
    have hR := depth_quotSMulTop_succ_eq_depth regR ((hmem x).1 hy)
    rw [depth_eq_of_linearEquiv e] at hR
    rw [← hR, ← depth_quotSMulTop_succ_eq_depth regT hy, Nat.cast_succ,
      ENat.add_le_add_iff_right ENat.one_ne_top, ENat.add_le_add_iff_right ENat.one_ne_top]
    exact ih

/-- Restricting scalars along a surjective homomorphism of local rings `S → T` preserves
the depth of a finite `T`-module when `T` is Noetherian. -/
theorem _root_.ModuleCat.depth_restrictScalars_of_surjective {S T : Type*} [CommRing S]
    [CommRing T] [IsLocalRing S] [IsLocalRing T] [IsNoetherianRing T] [Small.{v} S] [Small.{v} T]
    (f : S →+* T) (hf : Function.Surjective f) (N : ModuleCat.{v} T) [Module.Finite T N] :
    depth ((ModuleCat.restrictScalars f).obj N) = depth N := by
  -- The restricted module is `N` with the `S`-action through `f`.
  let := f.toAlgebra
  let : Module S N := Module.compHom N f
  have : IsScalarTower S T N := ⟨fun s t m ↦ mul_smul (f s) t m⟩
  exact depth_eq_depth_of_surjective (R := S) (T := T) (M := N) hf

/-- Restriction of scalars along a bijective homomorphism of local rings preserves depth,
without finiteness or Noetherian hypotheses. -/
theorem depth_eq_depth_of_bijective {T : Type*} [CommRing T] [IsLocalRing T] [Algebra R T]
    [Small.{v} T] [Module T M] [IsScalarTower R T M]
    (hbij : Function.Bijective (algebraMap R T)) :
    depth (ModuleCat.of R M) = depth (ModuleCat.of T M) := by
  let e := RingEquiv.ofBijective (algebraMap R T) hbij
  let E : ModuleCat.{v} T ≌ ModuleCat.{v} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  have h (X Y : ModuleCat.{v} T) : X.depth Y = (E.functor.obj X).depth (E.functor.obj Y) := by
    simp only [ModuleCat.depth]
    congr 1
    ext n
    exact forall₂_congr fun i _ ↦ (E.extAddEquiv X Y i).toEquiv.subsingleton_congr
  let eR : R ≃ₐ[R] T := AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl
  let k := (Ideal.quotientEquivAlg (maximalIdeal R) (maximalIdeal T) eR
    (map_ringEquiv_maximalIdeal e).symm).toLinearEquiv
  -- Transfer the quotient's scalar tower to the small model used in the definition of depth.
  have : IsScalarTower R T (Shrink.{v} (T ⧸ maximalIdeal T)) :=
    (equivShrink (T ⧸ maximalIdeal T)).symm.isScalarTower R T
  unfold depth Ideal.depth
  refine ((h _ _).trans ?_).symm
  have he : e.toRingHom = algebraMap R T := by ext; rfl
  dsimp only [E, ModuleCat.restrictScalarsEquivalenceOfRingEquiv]
  rw [he, ModuleCat.depth_eq_of_iso_left _
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := T) (Shrink.{v} (T ⧸ maximalIdeal T))),
    ModuleCat.depth_eq_of_iso_right _
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := T) M)]
  exact ModuleCat.depth_eq_of_linearEquiv
    ((Shrink.linearEquiv.{v} R (T ⧸ maximalIdeal T)).trans
      (k.symm.trans (Shrink.linearEquiv.{v} R (R ⧸ maximalIdeal R)).symm))
    (LinearEquiv.refl R M)

omit [Small.{v} R] in
/-- Dividing a Noetherian local ring `R` by an `R`-regular element `x` of its maximal ideal lowers
its depth by exactly one: `depth (R ⧸ (x)) + 1 = depth R`, the depth of `R ⧸ (x)` being taken over
itself. -/
theorem depth_quotient_span_singleton_add_one_eq_depth [IsNoetherianRing R] {x : R}
    (reg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    depth (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) + 1 =
      depth (ModuleCat.of R R) := by
  have := isNoetherianRing_of_surjective R _ _ (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  rw [← depth_eq_depth_of_surjective (R := R) Ideal.Quotient.mk_surjective,
    ← depth_eq_of_linearEquiv (QuotSMulTop.equivQuotSpanSingleton x)]
  exact depth_quotSMulTop_succ_eq_depth reg hx

end LocalDepth

/-- In a local ring `R` of depth at least two, the maximal ideal is not an associated prime
of `R ⧸ (b)` for a nonzerodivisor `b`: if `𝔪 c ⊆ (b)`, then `c ∈ (b)`. -/
theorem mem_span_singleton_of_forall_mul_mem_of_two_le_depth {R : Type u} [CommRing R]
    [IsLocalRing R] (hdepth : 2 ≤ depth (ModuleCat.of R R)) {b c : R}
    (hb : IsSMulRegular R b) (hc : ∀ z ∈ maximalIdeal R, z * c ∈ Ideal.span {b}) :
    c ∈ Ideal.span {b} := by
  by_cases hbm : b ∈ maximalIdeal R
  swap
  · rw [Ideal.span_singleton_eq_top.2 (notMem_maximalIdeal.1 hbm)]
    exact Submodule.mem_top
  have hspan (x : R) : x ∈ b • (⊤ : Submodule R R) ↔ x ∈ Ideal.span {b} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  -- `depth (R ⧸ (b)) + 1 = depth R ≥ 2`, so no nonzero map `R ⧸ 𝔪 → R ⧸ (b)` exists
  have hdepth' : depth (ModuleCat.of R (QuotSMulTop b R)) ≠ 0 := fun h ↦ by
    have h1 := depth_quotSMulTop_succ_eq_depth hb hbm
    rw [h, zero_add] at h1
    exact absurd (h1 ▸ hdepth) (by decide)
  have : Subsingleton (R ⧸ maximalIdeal R →ₗ[R] QuotSMulTop b R) :=
    not_nontrivial_iff_subsingleton.1 (mt depth_eq_zero_iff_nontrivial_linearMap.2 hdepth')
  -- the map `r ↦ r c` is such a map, and it sends `1` to the class of `c`
  let g : R ⧸ maximalIdeal R →ₗ[R] QuotSMulTop b R :=
    (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk c))
      fun z hz ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero, hspan]
        exact hc z hz
  have hg : g (Submodule.Quotient.mk 1) = 0 := by
    rw [Subsingleton.elim g 0, LinearMap.zero_apply]
  rwa [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul,
    Submodule.Quotient.mk_eq_zero, hspan] at hg

/-- **Algebraic Hartogs principle for fractions.** Let `R` be a Noetherian local ring of depth at
least two with total ring of fractions `K`. An element of `K` that lies in the image of `R_p` for
every prime `p` other than the maximal ideal lies in `R`: if for every such `p` some `t ∉ p` has
`t x ∈ R`, then `x ∈ R`. -/
theorem mem_range_algebraMap_of_two_le_depth {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]
    (hdepth : 2 ≤ depth (ModuleCat.of R R)) {x : K}
    (hx : ∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R →
      ∃ t ∉ p, algebraMap R K t * x ∈ (algebraMap R K).range) :
    x ∈ (algebraMap R K).range := by
  obtain ⟨⟨c, b⟩, hcb⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb : IsSMulRegular R (b : R) := (isRegular_iff_mem_nonZeroDivisors.2 b.property).left
  -- The ideal `J` of `r` with `r c ∈ (b)` lies in no prime other than the maximal ideal.
  let J : Ideal R := Submodule.comap (LinearMap.mulRight R c) (Ideal.span {(b : R)})
  have hJ (r : R) : r ∈ J ↔ r * c ∈ Ideal.span {(b : R)} := Iff.rfl
  have hrad : maximalIdeal R ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hJp, hp⟩ ↦ ?_
    by_contra hpm
    obtain ⟨t, htp, y, hy⟩ := hx p fun h ↦ hpm h.ge
    refine htp (hJp ((hJ t).2 (Ideal.mem_span_singleton'.2 ⟨y, ?_⟩)))
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, hy, ← hcb]
    ring
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  -- Descending induction on `k` with `𝔪 ^ k ≤ J`: if `𝔪 ^ (k + 1) ≤ J` and `w ∈ 𝔪 ^ k`, then
  -- `𝔪 (w c) ⊆ (b)`, so `w c ∈ (b)` since depth is at least two.
  have key : ∀ k, maximalIdeal R ^ k ≤ J → (1 : R) ∈ J := by
    intro k
    induction k with
    | zero => exact fun h ↦ h (by simp)
    | succ k ih =>
      refine fun h ↦ ih fun w hw ↦ (hJ w).2 ?_
      refine mem_span_singleton_of_forall_mul_mem_of_two_le_depth hdepth hb fun z hz ↦ ?_
      rw [← mul_assoc]
      exact (hJ _).1 (h (by rw [pow_succ']; exact Ideal.mul_mem_mul hz hw))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 ((hJ 1).1 (key n hn))
  refine ⟨y, (IsLocalization.map_units K b).mul_left_injective ?_⟩
  simp only [← map_mul, hy, one_mul, hcb]

/-- The depth of a module localized at a prime is independent of the presentations of
both the local ring and the localized module. -/
theorem depth_eq_of_isLocalizedModule {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (B : Type*) [CommRing B] [IsLocalRing B] [Algebra R B]
    [IsLocalization.AtPrime B p] {N : Type w} [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] [Small.{w} B] (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    depth (ModuleCat.of B N) =
      depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  let A := Localization.AtPrime p
  let e : A ≃ₐ[R] B := IsLocalization.algEquiv p.primeCompl A B
  let : Algebra A B := e.toRingHom.toAlgebra
  let : Module A N := .compHom N (algebraMap A B)
  have : IsScalarTower A B N := .of_compHom A B N
  have : IsScalarTower R A B := .of_algHom e.toAlgHom
  have : IsScalarTower R A N := .to₁₂₄ R A B N
  have : Small.{w} A := small_map e.toEquiv
  rw [← depth_eq_depth_of_bijective (R := A) e.bijective]
  exact (depth_eq_of_linearEquiv
    ((IsLocalizedModule.iso p.primeCompl f).extendScalarsOfIsLocalization p.primeCompl A)).symm

end IsLocalRing

namespace RingEquiv

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- Isomorphic local rings have the same depth over themselves. -/
theorem depth_self_eq (e : R ≃+* S) :
    depth (ModuleCat.of R R) = depth (ModuleCat.of S S) := by
  let : Algebra R S := e.toRingHom.toAlgebra
  let eR : R ≃ₐ[R] S := AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl
  -- Lift the regular module to a universe containing both scalar rings.
  let N := ULift.{u} S
  calc
    depth (ModuleCat.of R R) = depth (ModuleCat.of R N) :=
      depth_eq_of_linearEquiv (eR.toLinearEquiv.trans ULift.moduleEquiv.symm)
    _ = depth (ModuleCat.of S N) := depth_eq_depth_of_bijective e.bijective
    _ = depth (ModuleCat.of S S) := depth_eq_of_linearEquiv ULift.moduleEquiv

end RingEquiv

namespace Ideal

/-- For a prime `p` of a commutative ring `R`, the module localization `LocalizedModule
p.primeCompl R` has the same depth over `R_p` as the local ring `R_p` itself. -/
theorem depth_localizedModule_self {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl R)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :=
  IsLocalRing.depth_eq_of_linearEquiv <| (IsLocalizedModule.iso p.primeCompl
    (Algebra.linearMap R (Localization.AtPrime p))).extendScalarsOfIsLocalization p.primeCompl _

end Ideal

namespace Ideal.FG

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

open _root_.Module

/-- For a module `M` over a commutative ring `R` and a finitely generated prime `p` (any prime of
a Noetherian ring), the localization `M_p` has depth zero over `R_p` exactly when `p` is an
associated prime of `M`. -/
theorem depth_localizedModule_eq_zero_iff {p : Ideal R} [p.IsPrime] (hp : p.FG) :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) = 0 ↔
      p ∈ associatedPrimes R M :=
  (depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes <|
      Localization.AtPrime.map_eq_maximalIdeal (I := p) ▸ hp.map _).trans <|
    LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule
      (LocalizedModule.mkLinearMap p.primeCompl M) hp

/-- For a module `M` over a commutative ring `R` and a finitely generated prime `p` (any prime of
a Noetherian ring), the localization `M_p` has depth at least one over `R_p` exactly when `p` is
not an associated prime of `M`. -/
theorem one_le_depth_localizedModule_iff {p : Ideal R} [p.IsPrime] (hp : p.FG) :
    1 ≤ IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ↔
      p ∉ associatedPrimes R M := by
  rw [Order.one_le_iff_ne_zero, Ne, hp.depth_localizedModule_eq_zero_iff]

end Ideal.FG

namespace TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

open _root_.Module

/-- Let `a` be an `M`-regular element of a prime `p`. Dividing by `a` lowers the depth of the
localization at `p` by exactly one:
`depth (M ⧸ a M)_p + 1 = depth M_p`. -/
theorem depth_localizedModule_quotSMulTop_add_one {a : R}
    (reg : IsSMulRegular M a) (p : Ideal R) [p.IsPrime] (ha : a ∈ p) :
    depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl (QuotSMulTop a M))) +
      1 = depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  let Rₚ := Localization.AtPrime p
  have hmax : algebraMap R Rₚ a ∈ maximalIdeal Rₚ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p a).2 ha
  -- Localization commutes with the quotient by `a`.
  rw [IsLocalRing.depth_eq_of_linearEquiv (localizedQuotSMulTopEquiv M a p.primeCompl)]
  exact depth_quotSMulTop_succ_eq_depth (reg.of_isLocalizedModule (S := Rₚ) p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M)) hmax

open scoped nonZeroDivisors in
/-- For a nonzerodivisor `b` of a Noetherian ring `R` and a prime `Q` of `R ⧸ (b)` lying over the
prime `p` of `R`, the depth of the local ring `(R ⧸ (b))_Q` is one less than that of `R_p`. -/
theorem depth_localization_quotient_span_singleton_add_one [IsNoetherianRing R] {b : R}
    (hb : b ∈ R⁰) (p : Ideal R) [p.IsPrime] (Q : Ideal (R ⧸ Ideal.span {b})) [Q.IsPrime]
    [Q.LiesOver p] :
    depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) + 1 =
      depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) := by
  -- The local ring at `Q` is `R_p ⧸ (b)`.
  let e := (Localization.AtPrime.quotientEquiv _ p Q).toRingEquiv.trans
    (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton]) :
      _ ≃+* Localization.AtPrime p ⧸ Ideal.span {algebraMap R (Localization.AtPrime p) b})
  have := e.isLocalRing
  have hreg := IsLocalization.nonZeroDivisors_le_comap p.primeCompl (Localization.AtPrime p) hb
  rw [e.depth_self_eq]
  exact depth_quotient_span_singleton_add_one_eq_depth
    (isRegular_iff_mem_nonZeroDivisors.mpr hreg).isSMulRegular
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p b).mpr
      ((Ideal.span_singleton_le_iff_mem p).mp (Ideal.le_of_liesOver_quotient Q)))

end TauCeti

namespace Ideal

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {M : Type v} [AddCommGroup M] [Module R M] [Small.{v} R] [Module.Finite R M]

/-- Over a Noetherian local ring, localization of a finite module at a prime `p` lowers
depth by at most the Krull dimension of `R ⧸ p`. A zero localized module has infinite
depth, so the bound also applies when `p` is outside the support of `M`.
See [Stacks Project, Tag 0FCC](https://stacks.math.columbia.edu/tag/0FCC) and the corresponding
[AxiomMath/Stacks formalization](
https://github.com/AxiomMath/Stacks/blob/ea58435651f8d008abd1b5ec5e534e75a56957bb/StacksFrontier/RingTheory/Depth/Localization.lean#L540-L603).
-/
theorem depth_le_depth_localizedModule_add_ringKrullDim_quotient (p : Ideal R) [p.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p)
        (LocalizedModule p.primeCompl M)) : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  rw [← P.coheight_eq_ringKrullDim_quotient, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← ENat.forall_natCast_le_iff_le]
  intro n hn
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    by_cases hdim : ((n + 1 : ℕ) : ℕ∞) ≤ Order.coheight P
    · exact hdim.trans (le_add_of_nonneg_left zero_le)
    -- An associated prime containing p would bound the depth by the coheight of p.
    obtain ⟨x, hxp, hreg⟩ := (p.exists_mem_isSMulRegular_iff (M := M)).2 fun q hq hpq ↦ by
      let Q : PrimeSpectrum R := ⟨q, hq.isPrime⟩
      have hQ : IsLocalRing.depth (ModuleCat.of R M) ≤ Order.coheight Q := by
        apply WithBot.coe_le_coe.mp
        rw [Q.coheight_eq_ringKrullDim_quotient]
        exact depth_le_ringKrullDim_quotient_of_isAssociatedPrime hq
      have hPQ : P ≤ Q := (PrimeSpectrum.asIdeal_le_asIdeal P Q).1 hpq
      exact hdim (hn.trans (hQ.trans (Order.coheight_anti hPQ)))
    -- Quotient by x on both sides. Each depth is the corresponding quotient depth plus one.
    have hquot := depth_quotSMulTop_succ_eq_depth hreg (le_maximalIdeal_of_isPrime p hxp)
    rw [← hquot, Nat.cast_succ, ENat.add_le_add_iff_right ENat.one_ne_top] at hn
    have hloc := TauCeti.depth_localizedModule_quotSMulTop_add_one hreg p hxp
    rw [Nat.cast_succ, ← hloc, add_right_comm _ 1, ENat.add_le_add_iff_right ENat.one_ne_top]
    exact ih hn

/-- The depth bound under localization holds for any choice of localized ring `B` and
localized module `N` presented by the map `f`. -/
theorem depth_le_depth_add_ringKrullDim_quotient_of_isLocalizedModule (p : Ideal R) [p.IsPrime]
    (B : Type*) [CommRing B] [IsLocalRing B] [Algebra R B] [IsLocalization.AtPrime B p]
    {N : Type w} [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] [Small.{w} B]
    (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤
      (IsLocalRing.depth (ModuleCat.of B N) : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by
  rw [depth_eq_of_isLocalizedModule p B f]
  exact depth_le_depth_localizedModule_add_ringKrullDim_quotient (M := M) p

end Ideal
