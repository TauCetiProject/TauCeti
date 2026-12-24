/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index
public import TauCeti.RingTheory.RamificationInertia.Inertia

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
  preserves the valuation.
* `HeightOneSpectrum.unitsMap_adicCompletionExtension_mem_unitFiltration_iff_of_finrank_eq_one`:
  when `[L_w : K_v] = 1`, `K_v → L_w` matches the steps of the unit filtrations.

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

/-- With local degree `[L_w : K_v] = 1`, the prime `w` is unramified over `v`. -/
theorem ramificationIdx_eq_one_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    w.asIdeal.ramificationIdx R = 1 :=
  (mul_eq_one.1 ((finrank_adicCompletion v w).symm.trans h1)).1

/-- With local degree `[L_w : K_v] = 1`, the inertia degree of `w` over `v` is one. -/
theorem inertiaDeg_eq_one_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    w.asIdeal.inertiaDeg R = 1 :=
  (mul_eq_one.1 ((finrank_adicCompletion v w).symm.trans h1)).2

/-- With local degree `[L_w : K_v] = 1`, the residue fields of `w` and `v` have the same order. -/
theorem natCard_quotient_eq_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) :
    Nat.card (B ⧸ w.asIdeal) = Nat.card (R ⧸ v.asIdeal) := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply,
    ← Ideal.cardQuot_pow_inertiaDeg_of_finite v.asIdeal w.asIdeal,
    inertiaDeg_eq_one_of_finrank_eq_one v w h1, pow_one]

/-- With local degree `[L_w : K_v] = 1`, the canonical map `K_v → L_w` preserves the
valuation. -/
theorem valued_adicCompletionExtension_of_finrank_eq_one
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) (x : v.adicCompletion K) :
    Valued.v (v.adicCompletionExtension K L w x) = Valued.v x := by
  rw [valued_adicCompletionExtension, ramificationIdx_eq_one_of_finrank_eq_one v w h1, pow_one]

/-- With local degree `[L_w : K_v] = 1`, the canonical map `K_v → L_w` matches the steps of the
unit filtrations. -/
theorem unitsMap_adicCompletionExtension_mem_unitFiltration_iff_of_finrank_eq_one
    [Finite (R ⧸ v.asIdeal)]
    (h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion L) = 1) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    Units.map (v.adicCompletionExtension K L w).toMonoidHom x ∈
        TauCeti.unitFiltration (w.adicCompletion L) n ↔
      x ∈ TauCeti.unitFiltration (v.adicCompletion K) n := by
  have hsub : v.adicCompletionExtension K L w (x : v.adicCompletion K) - 1 =
      v.adicCompletionExtension K L w ((x : v.adicCompletion K) - 1) := by
    rw [map_sub, map_one]
  simp only [mem_unitFiltration_adicCompletion_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  rw [hsub, valued_adicCompletionExtension_of_finrank_eq_one v w h1,
    valued_adicCompletionExtension_of_finrank_eq_one v w h1]

end IsDedekindDomain.HeightOneSpectrum
