/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Coprime.Basic

/-!
# Canonical fractions and fraction graphs for products of valuation subrings

For a valuation subring `O` of a field `K`, every `x : K` is written canonically as
`O.numerator x / O.denominator x` with `O.denominator x = 1` if `x ∈ O` and `x⁻¹` otherwise,
and `O.numerator x = x * O.denominator x`.

For a family of valuation subrings `O i ⊆ F i` and a ring homomorphism `f : (∀ i, O i) →+* C`,
`TauCeti.ValuationSubring.fractionGraph O f` is the subring of `(∀ i, F i) × C` consisting of pairs
`(x, c)` witnessed by `r, r' : ∀ i, O i` with `f r` a unit, `r' = r * x`, and `f r' = f r * c`.
Conceptually, `fractionGraph O f` is the graph of the partial value map `x ↦ c` induced by `f`:
`(x, c) ∈ fractionGraph O f` means that `f` assigns `x` the *finite value* `c` (while the absence
of any such `c` corresponds to `x` taking the value `∞`). Componentwise coprimality of canonical
numerators and denominators characterizes membership by `f (numerator x) = f (denominator x) * c`,
showing in particular that finite values are unique. This fraction graph is the
commutative-algebraic ingredient for constructing spaces of places in proper base change
(Scholze §19).

## Main definitions and results

* `ValuationSubring.denominator`, `ValuationSubring.numerator`,
  `ValuationSubring.denominator_of_mem`, `ValuationSubring.coe_denominator_of_notMem`,
  `ValuationSubring.denominator_ne_zero`, `ValuationSubring.coe_numerator`,
  `ValuationSubring.coe_numerator_div_coe_denominator`, `ValuationSubring.numerator_of_mem`,
  `ValuationSubring.numerator_of_notMem`: canonical denominator and numerator in `O`.
* `TauCeti.ValuationSubring.isCoprime_pi_denominator_numerator`,
  `TauCeti.ValuationSubring.isUnit_map_denominator_iff_dvd_numerator`: componentwise coprimality
  and the unit-vs-divisibility criterion.
* `TauCeti.ValuationSubring.fractionGraph`,
  `TauCeti.ValuationSubring.mem_fractionGraph_iff_exists`,
  `TauCeti.ValuationSubring.mem_fractionGraph_iff`,
  `TauCeti.ValuationSubring.isUnit_map_denominator_of_mem_fractionGraph`,
  `TauCeti.ValuationSubring.eq_of_mem_fractionGraph`,
  `TauCeti.ValuationSubring.mem_fractionGraph_of_forall_mem`,
  `TauCeti.ValuationSubring.mem_fractionGraph_comp`,
  `TauCeti.ValuationSubring.mem_fractionGraph_comp_evalRingHom`,
  `TauCeti.ValuationSubring.mem_fractionGraph_iff_of_mul_eq`: the fraction graph subring and its
  properties.

## References

* P. Scholze, *Étale cohomology of diamonds*, §19 (spaces of places after R. Huber, 1993).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file `src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean`
(`New.Variety.ResiduePlace.{denominator, numerator, isCoprime_denominator_numerator,
isUnit_denominator_iff_dvd_numerator, fractionGraph, mem_fractionGraph, placeGraph_unique,
placeGraph_map, mem_fractionGraph_projHom}`).
-/

public section

namespace ValuationSubring

section Single
variable {K : Type*} [Field K] (O : ValuationSubring K)

open scoped Classical in
/-- The canonical denominator of `x : K` in `O`: `1` if `x ∈ O`, and `x⁻¹` otherwise. -/
noncomputable def denominator (x : K) : O :=
  if h : x ∈ O then 1 else ⟨x⁻¹, (O.mem_or_inv_mem' x).resolve_left h⟩

open scoped Classical in
/-- The canonical numerator of `x : K` in `O`: `x * O.denominator x` (`x` if `x ∈ O`, else `1`). -/
noncomputable def numerator (x : K) : O :=
  ⟨x * O.denominator x, by
    by_cases hx : x ∈ O
    · simp [denominator, hx]
    · have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
      simp [denominator, hx, mul_inv_cancel₀ hx0]⟩

@[simp] theorem denominator_of_mem {x : K} (hx : x ∈ O) : O.denominator x = 1 := by
  simp [denominator, hx]

@[simp] theorem coe_denominator_of_notMem {x : K} (hx : x ∉ O) : (O.denominator x : K) = x⁻¹ := by
  simp [denominator, hx]

@[simp] theorem denominator_ne_zero (x : K) : O.denominator x ≠ 0 := by
  by_cases hx : x ∈ O
  · simp [hx]
  · have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
    rw [ne_eq, ← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_denominator_of_notMem O hx]
    exact inv_ne_zero hx0

@[simp] theorem coe_numerator (x : K) : (O.numerator x : K) = x * O.denominator x := by
  simp [numerator]

@[simp] theorem coe_numerator_div_coe_denominator (x : K) :
    (O.numerator x : K) / O.denominator x = x := by
  rw [coe_numerator, mul_div_cancel_right₀]
  exact_mod_cast O.denominator_ne_zero x

@[simp] theorem numerator_of_mem {x : K} (hx : x ∈ O) : O.numerator x = ⟨x, hx⟩ := by
  ext; simp [hx]

@[simp] theorem numerator_of_notMem {x : K} (hx : x ∉ O) : O.numerator x = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
  ext
  simp [hx, mul_inv_cancel₀ hx0]

end Single

end ValuationSubring

namespace TauCeti.ValuationSubring

section Product
variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)] (O : ∀ i, ValuationSubring (F i))

/-- Componentwise canonical denominators and numerators are coprime in `∀ i, O i`. -/
theorem isCoprime_pi_denominator_numerator (x : ∀ i, F i) :
    IsCoprime (fun i ↦ (O i).denominator (x i)) (fun i ↦ (O i).numerator (x i)) := by
  refine ⟨1 - fun i ↦ (O i).numerator (x i), 1, funext fun i ↦ ?_⟩
  by_cases hx : x i ∈ O i <;> simp [hx]

/-- Under `f : (∀ i, O i) →+* C`, the image of the canonical denominator of `x` is a unit iff it
divides the image of the canonical numerator. -/
theorem isUnit_map_denominator_iff_dvd_numerator {C : Type*} [CommSemiring C]
    (f : (∀ i, O i) →+* C) (x : ∀ i, F i) :
    IsUnit (f fun i ↦ (O i).denominator (x i)) ↔
      f (fun i ↦ (O i).denominator (x i)) ∣ f (fun i ↦ (O i).numerator (x i)) :=
  ⟨IsUnit.dvd, ((isCoprime_pi_denominator_numerator O x).map f).isUnit_of_dvd⟩

/-- The fraction graph of `f : (∀ i, O i) →+* C`: the subring of `(∀ i, F i) × C` of pairs
`(x, c)` witnessed by `r, r' : ∀ i, O i` with `f r` a unit, `r' = r * x`, and `f r' = f r * c`. -/
noncomputable def fractionGraph {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C) :
    Subring ((∀ i, F i) × C) :=
  letI : Algebra (∀ i, O i) (∀ i, F i) :=
    (RingHom.pi fun i ↦ (O i).subtype.comp (Pi.evalRingHom (fun j ↦ O j) i)).toAlgebra
  letI : Algebra (∀ i, O i) C := f.toAlgebra
  ((⊥ : Subalgebra (∀ i, O i) ((∀ i, F i) × C)).saturation
    ((⊥ : Subalgebra (∀ i, O i) ((∀ i, F i) × C)).toSubmonoid ⊓
      (IsUnit.submonoid C).comap (RingHom.snd (∀ i, F i) C))
    inf_le_left).toSubring

/-- A pair `(x, c)` lies in `fractionGraph O f` iff it is witnessed by `r, r' : ∀ i, O i` with
`IsUnit (f r)`, `(r' i : F i) = (r i : F i) * x i` for all `i`, and `f r' = f r * c`. -/
theorem mem_fractionGraph_iff_exists {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} {c : C} :
    (x, c) ∈ fractionGraph O f ↔
      ∃ r r' : ∀ i, O i, IsUnit (f r) ∧ (∀ i, (r' i : F i) = (r i : F i) * x i) ∧
        f r' = f r * c := by
  let : Algebra (∀ i, O i) (∀ i, F i) :=
    (RingHom.pi fun i ↦ (O i).subtype.comp (Pi.evalRingHom (fun j ↦ O j) i)).toAlgebra
  let : Algebra (∀ i, O i) C := f.toAlgebra
  have hmap (r : ∀ i, O i) :
      algebraMap (∀ i, O i) ((∀ i, F i) × C) r = (fun i ↦ (r i : F i), f r) := by
    ext <;> rfl
  simp only [fractionGraph, Subalgebra.mem_toSubring, Subalgebra.mem_saturation_iff,
    Submonoid.mem_inf, Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring,
    Submonoid.mem_comap, IsUnit.mem_submonoid_iff, Algebra.mem_bot, Set.mem_range, hmap,
    RingHom.coe_snd, smul_eq_mul, and_assoc, exists_exists_eq_and, Prod.mk_mul_mk,
    Prod.mk.injEq, funext_iff, Pi.mul_apply, exists_and_left]

/-- A pair `(x, c)` lies in `fractionGraph O f` iff `f (numerator x) = f (denominator x) * c`. -/
theorem mem_fractionGraph_iff {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} {c : C} :
    (x, c) ∈ fractionGraph O f ↔
      f (fun i ↦ (O i).numerator (x i)) = f (fun i ↦ (O i).denominator (x i)) * c := by
  rw [mem_fractionGraph_iff_exists]
  constructor
  · rintro ⟨r, r', hr, h_fst, h_snd⟩
    have h_key : r * (fun i ↦ (O i).numerator (x i)) = (fun i ↦ (O i).denominator (x i)) * r' := by
      ext i
      simp [h_fst i, mul_left_comm, mul_comm, mul_assoc]
    refine hr.mul_left_cancel ?_
    calc f r * f (fun i ↦ (O i).numerator (x i))
        = f (fun i ↦ (O i).denominator (x i)) * f r' := by rw [← map_mul, h_key, map_mul]
      _ = f r * (f (fun i ↦ (O i).denominator (x i)) * c) := by rw [h_snd, mul_left_comm]
  · intro h
    refine ⟨fun i ↦ (O i).denominator (x i), fun i ↦ (O i).numerator (x i),
      (isUnit_map_denominator_iff_dvd_numerator O f x).mpr ⟨c, h⟩, ?_, h⟩
    intro i
    simp [mul_comm]

/-- If `(x, c)` lies in `fractionGraph O f`, then `f` maps the canonical denominator of `x` to a
unit. -/
theorem isUnit_map_denominator_of_mem_fractionGraph {C : Type*} [CommRing C]
    {f : (∀ i, O i) →+* C} {x : ∀ i, F i} {c : C} (h : (x, c) ∈ fractionGraph O f) :
    IsUnit (f fun i ↦ (O i).denominator (x i)) :=
  (isUnit_map_denominator_iff_dvd_numerator O f x).mpr ⟨c, (mem_fractionGraph_iff O f).mp h⟩

/-- Every `x : ∀ i, F i` has at most one finite value in `fractionGraph O f`. -/
theorem eq_of_mem_fractionGraph {C : Type*} [CommRing C] {f : (∀ i, O i) →+* C}
    {x : ∀ i, F i} {c d : C}
    (hc : (x, c) ∈ fractionGraph O f) (hd : (x, d) ∈ fractionGraph O f) : c = d :=
  (isUnit_map_denominator_of_mem_fractionGraph O hc).mul_left_cancel
    (((mem_fractionGraph_iff O f).mp hc).symm.trans ((mem_fractionGraph_iff O f).mp hd))

/-- On integral points `x` with `x i ∈ O i` for all `i`, `fractionGraph O f` contains the graph
of `f`. -/
@[simp] theorem mem_fractionGraph_of_forall_mem {C : Type*} [CommRing C] (f : (∀ i, O i) →+* C)
    {x : ∀ i, F i} (hx : ∀ i, x i ∈ O i) :
    (x, f fun i ↦ ⟨x i, hx i⟩) ∈ fractionGraph O f := by
  rw [mem_fractionGraph_iff]
  simp [hx, ← Pi.one_def]

/-- Pushing `(x, c) ∈ fractionGraph O f` along `k : C →+* C'` gives
`(x, k c) ∈ fractionGraph O (k.comp f)`. -/
theorem mem_fractionGraph_comp {C C' : Type*} [CommRing C] [CommRing C']
    {f : (∀ i, O i) →+* C} (k : C →+* C') {x : ∀ i, F i} {c : C}
    (h : (x, c) ∈ fractionGraph O f) : (x, k c) ∈ fractionGraph O (k.comp f) := by
  rw [mem_fractionGraph_iff] at h ⊢; simp [h]

/-- For a map factoring through the `i`-th projection, every `x` with `x i ∈ O i` has value
`ψ ⟨x i, hx⟩` in the fraction graph. -/
theorem mem_fractionGraph_comp_evalRingHom {C : Type*} [CommRing C] (i : ι) (ψ : O i →+* C)
    {x : ∀ i, F i} (hx : x i ∈ O i) :
    (x, ψ ⟨x i, hx⟩) ∈ fractionGraph O (ψ.comp (Pi.evalRingHom (fun j ↦ O j) i)) := by
  rw [mem_fractionGraph_iff]; simp [hx]

/-- Two ring homomorphisms with the same ratio at `x` assign `x` the same finite values. -/
theorem mem_fractionGraph_iff_of_mul_eq {C : Type*} [CommRing C] {f g : (∀ i, O i) →+* C}
    {x : ∀ i, F i}
    (h : f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) =
      g (fun i ↦ (O i).numerator (x i)) * f (fun i ↦ (O i).denominator (x i)))
    {c : C} : (x, c) ∈ fractionGraph O f ↔ (x, c) ∈ fractionGraph O g := by
  have h_imp : ∀ {f g : (∀ i, O i) →+* C},
      f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) =
        g (fun i ↦ (O i).numerator (x i)) * f (fun i ↦ (O i).denominator (x i)) →
      (x, c) ∈ fractionGraph O f → (x, c) ∈ fractionGraph O g := by
    intro f g hfg hf
    have h_unit := isUnit_map_denominator_of_mem_fractionGraph O hf
    rw [mem_fractionGraph_iff] at hf ⊢
    refine h_unit.mul_left_cancel ?_
    calc f (fun i ↦ (O i).denominator (x i)) * g (fun i ↦ (O i).numerator (x i))
        = f (fun i ↦ (O i).numerator (x i)) * g (fun i ↦ (O i).denominator (x i)) := by
          rw [hfg, mul_comm]
      _ = f (fun i ↦ (O i).denominator (x i)) * (g (fun i ↦ (O i).denominator (x i)) * c) := by
          rw [hf, mul_right_comm, mul_assoc]
  exact ⟨h_imp h, h_imp h.symm⟩

end Product
end TauCeti.ValuationSubring
