/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension

/-!
# The local degree of a completion is `e · f`

Let `R ⊆ B` be Dedekind domains with fraction fields `K ⊆ L`, and let `w` be a height-one prime of
`B` lying over the height-one prime `v` of `R`, with `w` of finite residue field. The completions
`K_v` and `L_w` are then nonarchimedean local fields for the canonical algebra structure of the
`AdicCompletionExtension` scope, and the degree of the second over the first is

`[L_w : K_v] = e(w ∣ v) · f(w ∣ v)`,

the product of the ramification index and the inertia degree of `w` over `R`. Both factors on the
right are global invariants of the extension `R ⊆ B`, so this formula turns a sum of local degrees
over the primes `w` above `v` into `∑_{w ∣ v} e(w ∣ v) · f(w ∣ v)`, which the fundamental identity
of Dedekind domains evaluates as the global degree `[L : K]`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion`: the degree of `L_w` over `K_v` is
  `w.asIdeal.ramificationIdx R * w.asIdeal.inertiaDeg R`.
* `IsDedekindDomain.HeightOneSpectrum.natCard_quotient_eq_of_finrank_eq_one`,
  `IsDedekindDomain.HeightOneSpectrum.valued_adicCompletionExtension_of_finrank_eq_one`: when
  `[L_w : K_v] = 1`, the residue fields of `w` and `v` have the same order and `K_v → L_w`
  preserves the valuation. The results on local degree one need no finiteness of residue fields.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §6.
-/

public section
noncomputable section

open IsDedekindDomain
open scoped AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
  [Finite (B ⧸ w.asIdeal)]

/-- **The local degree of a completion.** For `w` a height-one prime of `B` over the height-one
prime `v` of `R`, with finite residue field, the degree of `L_w` over `K_v` for the canonical
algebra structure of `adicCompletionExtension` is the product of the ramification index and the
inertia degree of `w` over `R`. -/
@[simp]
theorem finrank_adicCompletion :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx R * w.asIdeal.inertiaDeg R := by
  -- the residue field of `v` embeds in the residue field of `w`, so it is finite too
  have : Finite (R ⧸ v.asIdeal) :=
    .of_injective _ (FaithfulSMul.algebraMap_injective (R ⧸ v.asIdeal) (B ⧸ w.asIdeal))
  rw [← TauCeti.ramificationIndex_mul_inertiaDegree (v.adicCompletion K) (w.adicCompletion L),
    ramificationIndex_adicCompletion, TauCeti.inertiaDegree_def,
    finrank_residueField_adicCompletion]

/-! ### Completions of local degree one -/

omit [Finite (B ⧸ w.asIdeal)] in
/-- With local degree `[L_w : K_v] = 1`, the prime `w` is unramified over `v`. -/
theorem ramificationIdx_eq_one_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    w.asIdeal.ramificationIdx R = 1 := by
  -- a uniformizer of `L_w` comes from `K_v`, so its valuation `exp (-1)` is an `e`-th power
  obtain ⟨y, hy⟩ := w.valuedAdicCompletion_surjective L (WithZero.exp (-1))
  obtain ⟨x, rfl⟩ := (adicCompletionExtension_bijective_of_finrank_eq_one v w h1).2 y
  rw [valued_adicCompletionExtension] at hy
  have hlog := congrArg WithZero.log hy
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at hlog
  have := Int.eq_one_or_neg_one_of_mul_eq_neg_one hlog
  lia

omit [Finite (B ⧸ w.asIdeal)] in
/-- With local degree `[L_w : K_v] = 1`, the inertia degree of `w` over `v` is one. -/
theorem inertiaDeg_eq_one_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    w.asIdeal.inertiaDeg R = 1 := by
  -- `K_v → L_w` is surjective, hence so are `𝒪_v → 𝒪_w` and the map of residue fields
  have hsurj : Function.Surjective
      (algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) := by
    rw [algebraMap_adicCompletionIntegersExtensionAlgebra]
    exact adicCompletionIntegersExtension_surjective_of_surjective K L v w
      (adicCompletionExtension_bijective_of_finrank_eq_one v w h1).2
  rw [← finrank_residueField_adicCompletionIntegers (K := K) (L := L) v w]
  refine Module.finrank_of_bijective_algebraMap ⟨FaithfulSMul.algebraMap_injective _ _, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨IsLocalRing.residue _ x, IsLocalRing.ResidueField.algebraMap_residue x⟩

omit [Finite (B ⧸ w.asIdeal)] in
/-- With local degree `[L_w : K_v] = 1`, the residue fields of `w` and `v` have the same order. -/
theorem natCard_quotient_eq_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    Nat.card (B ⧸ w.asIdeal) = Nat.card (R ⧸ v.asIdeal) := by
  have hf := inertiaDeg_eq_one_of_finrank_eq_one v w h1
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal] at hf
  let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hf
  exact (Nat.card_congr (.ofBijective _ hbij)).symm

omit [Finite (B ⧸ w.asIdeal)] in
/-- With local degree `[L_w : K_v] = 1`, the canonical map `K_v → L_w` preserves the
valuation. -/
theorem valued_adicCompletionExtension_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) (x : v.adicCompletion K) :
    Valued.v (v.adicCompletionExtension K L w x) = Valued.v x := by
  rw [valued_adicCompletionExtension, ramificationIdx_eq_one_of_finrank_eq_one v w h1, pow_one]

end IsDedekindDomain.HeightOneSpectrum
