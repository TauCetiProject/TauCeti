/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Valuation.Ideal.Map
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Extensions of valuation domains

An *extension* of a valuation domain `V` is an injective local homomorphism `e : V →+* W` into a
valuation domain `W`. Such extensions are the enlargements of test rings allowed in the
valuative lifting conditions defining v-covers and arc-covers. This file proves two facts about
them.

First, an injective local homomorphism from a valuation domain to a local domain is faithfully
flat: over a valuation domain torsion-free modules are flat, and a flat local homomorphism of
local rings is faithfully flat.

Second, extensions of valuation domains of rank at most one can be cut down to rank at most one.
If `V` is a domain of Krull dimension at most one and `e : V →+* W` is an injective local
homomorphism to a local ring, then there is a homomorphism `g : W →+* W'` to a valuation domain
`W'` of Krull dimension at most one such that `g ∘ e` is again injective and local. One may first
replace `W` by a valuation domain dominating a prime of `W` over `0` and the maximal ideal of `W`.
When `V` is a field one takes for `W'` the residue field of `W`. Otherwise fix a nonzero nonunit
`t` of `V`, let `q` be the largest ideal of `W` meeting the image of `V` only in zero, and let `r`
be the radical of `t (W ⧸ q)`; then `W' = (W ⧸ q)_r`, whose spectrum is the interval between `q`
and `r` in `Spec W`. Every nonzero prime of `W ⧸ q` meets `V` in a nonzero prime, hence in the
maximal ideal of `V`, and so contains `r`. Thus `W'` has only the two primes `0` and `r W'`.

The second fact shows that every v-cover is an arc-cover; the first shows that over a valuation
domain of rank at most one every arc-cover is a v-cover.

## Main results

* `RingHom.FaithfullyFlat.of_injective_of_isLocalHom`: an injective local homomorphism from a
  valuation domain to a local domain is faithfully flat.
* `RingHom.FaithfullyFlat.kerLift_of_isLocalHom`: a local homomorphism from a valuation domain
  to a local domain is faithfully flat modulo its kernel.
* `RingHom.exists_krullDimLE_one_injective_isLocalHom_comp`: an injective local homomorphism from
  a domain of Krull dimension at most one to a local ring is followed by a homomorphism to a
  valuation domain of rank at most one whose composite with it is again injective and local.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), proof of
  Proposition 2.1.
* [Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539) (torsion-free modules
  over valuation rings are flat).
-/

public section

universe u

open IsLocalRing

namespace RingHom

/-- An injective local homomorphism from a valuation domain to a local domain is faithfully
flat. -/
theorem FaithfullyFlat.of_injective_of_isLocalHom {V W : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [CommRing W] [IsDomain W] [IsLocalRing W] {e : V →+* W}
    (he : Function.Injective e) [IsLocalHom e] : e.FaithfullyFlat := by
  algebraize [e]
  have : Module.Flat V W := Module.Flat.of_algebraMap_injective_of_isBezout he
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- A local homomorphism `f` from a valuation domain to a local domain is faithfully flat
modulo its kernel: `f.kerLift : V ⧸ ker f →+* W` is faithfully flat. -/
theorem FaithfullyFlat.kerLift_of_isLocalHom {V W : Type*} [CommRing V] [IsDomain V]
    [ValuationRing V] [CommRing W] [IsDomain W] [IsLocalRing W] (f : V →+* W) [IsLocalHom f] :
    f.kerLift.FaithfullyFlat := by
  -- `V ⧸ ker f` is a valuation domain and `f.kerLift` is injective and local.
  have := ker_isPrime f
  have : ValuationRing (V ⧸ ker f) :=
    Ideal.Quotient.mk_surjective.valuationRing (Ideal.Quotient.mk (ker f))
  have : IsLocalHom f.kerLift := ⟨fun x hx ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [kerLift_mk] at hx
    exact (isUnit_of_map_unit f x hx).map _⟩
  exact of_injective_of_isLocalHom f.kerLift_injective

/-- The case of `RingHom.exists_krullDimLE_one_injective_isLocalHom_comp` in which `V` is a
field: the residue field of `W` is a valuation domain of rank zero. -/
private theorem exists_krullDimLE_one_injective_isLocalHom_comp_of_forall_isUnit {V : Type*}
    [CommRing V] {W : Type u} [CommRing W] [IsLocalRing W] (e : V →+* W)
    (hV : ∀ t : V, t ≠ 0 → IsUnit t) :
    ∃ (W' : Type u) (_ : CommRing W') (_ : IsDomain W') (_ : ValuationRing W')
      (_ : Ring.KrullDimLE 1 W') (g : W →+* W'),
      Function.Injective (g.comp e) ∧ IsLocalHom (g.comp e) := by
  refine ⟨ResidueField W, inferInstance, inferInstance, inferInstance, inferInstance, residue W,
    (injective_iff_map_eq_zero _).mpr fun x hx => ?_, ⟨fun x hx => ?_⟩⟩
  · by_contra h0
    exact ((hV x h0).map ((residue W).comp e)).ne_zero hx
  · by_cases h0 : x = 0
    · simp [h0] at hx
    · exact hV x h0

/-- The case of `RingHom.exists_krullDimLE_one_injective_isLocalHom_comp` in which `V` has a
nonzero nonunit `t`: the valuation domain `W'` is the localization of `W ⧸ q` at the radical of
the ideal generated by `t`, where `q` is the largest ideal of `W` meeting `V` only in zero. -/
private theorem exists_krullDimLE_one_injective_isLocalHom_comp_of_ne_zero {V : Type*}
    [CommRing V] [IsDomain V] [IsLocalRing V] [Ring.KrullDimLE 1 V] {W : Type u} [CommRing W]
    [IsDomain W] [ValuationRing W] (e : V →+* W) (he : Function.Injective e) [IsLocalHom e]
    {t : V} (ht0 : t ≠ 0) (ht : ¬IsUnit t) :
    ∃ (W' : Type u) (_ : CommRing W') (_ : IsDomain W') (_ : ValuationRing W')
      (_ : Ring.KrullDimLE 1 W') (g : W →+* W'),
      Function.Injective (g.comp e) ∧ IsLocalHom (g.comp e) := by
  obtain ⟨q, hq⟩ := Ideal.exists_isGreatest_comap_le e ⊥
    ((RingHom.injective_iff_ker_eq_bot e).mp he).le
  have : q.IsPrime := Ideal.isPrime_of_isGreatest_comap_le e hq
  let e₁ : V →+* W ⧸ q := (Ideal.Quotient.mk q).comp e
  have : IsLocalHom (Ideal.Quotient.mk q) := .of_surjective _ Ideal.Quotient.mk_surjective
  have he₁ : Function.Injective e₁ := (injective_iff_map_eq_zero e₁).mpr fun x hx =>
    (Ideal.mem_bot (R := V)).mp (hq.1 ((Ideal.Quotient.eq_zero_iff_mem (I := q)).mp hx))
  -- A nonzero prime `P` of `W ⧸ q` meets `V` in a nonzero prime, that is in `maximalIdeal V`,
  -- so `P` contains the image of `t`; hence it contains the radical `r` of `t (W ⧸ q)`.
  let r : Ideal (W ⧸ q) := (Ideal.span {e₁ t}).radical
  have hr_le (P : Ideal (W ⧸ q)) (hP : P.IsPrime) (hP0 : P ≠ ⊥) : r ≤ P := by
    have hne : P.comap e₁ ≠ ⊥ := fun h => hP0 <| by
      have hle : P.comap (Ideal.Quotient.mk q) ≤ q :=
        hq.2 (by rw [Set.mem_ofPred_eq, Ideal.comap_comap]; exact h.le)
      rw [eq_bot_iff, ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P,
        ← Ideal.map_quotient_self q]
      exact Ideal.map_mono hle
    have hmax : P.comap e₁ = maximalIdeal V :=
      eq_maximalIdeal ((Ideal.comap_isPrime e₁ P).isMaximal_of_ne_bot hne)
    rw [hP.radical_le_iff, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap, hmax]
    exact ht
  have htr : e₁ t ∈ r := Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have hr_top : r ≠ ⊤ := by
    rw [Ne, Ideal.radical_eq_top, Ideal.span_singleton_eq_top]
    exact fun h => ht (h.of_map e₁)
  have : r.IsPrime := Ideal.IsRadical.isPrime_of_ne_top (Ideal.radical_isRadical _) hr_top
  have hr : r.comap e₁ = maximalIdeal V := eq_maximalIdeal <|
    (Ideal.comap_isPrime e₁ r).isMaximal_of_ne_bot fun h =>
      ht0 (by rw [← Ideal.mem_bot, ← h]; exact htr)
  -- The primes of `(W ⧸ q)_r` are `0` and its maximal ideal.
  let W' := Localization.AtPrime r
  have : Ring.KrullDimLE 1 W' := Ring.KrullDimLE.mk₁' fun I hI0 hI => by
    have hJ : (I.comap (algebraMap (W ⧸ q) W')).IsPrime := Ideal.comap_isPrime _ I
    have hJr : I.comap (algebraMap (W ⧸ q) W') ≤ r := Set.disjoint_compl_left_iff_subset.mp
      ((IsLocalization.isPrime_iff_isPrime_disjoint r.primeCompl W' I).mp hI).2
    have hJ0 : I.comap (algebraMap (W ⧸ q) W') ≠ ⊥ := fun h => hI0 <| by
      rw [← IsLocalization.map_under r.primeCompl W' I, Ideal.under, h, Ideal.map_bot]
    rw [← IsLocalization.map_under r.primeCompl W' I, Ideal.under, le_antisymm hJr (hr_le _ hJ hJ0),
      Localization.AtPrime.map_eq_maximalIdeal]
    exact maximalIdeal.isMaximal W'
  refine ⟨W', inferInstance, inferInstance, inferInstance, this,
    (algebraMap (W ⧸ q) W').comp (Ideal.Quotient.mk q),
    (IsLocalization.injective W' r.primeCompl_le_nonZeroDivisors).comp he₁,
    ⟨fun x hx => of_not_not fun hxu => ?_⟩⟩
  -- A nonunit `x` of `V` lies in `maximalIdeal V = r.comap e₁`, so it maps into `r`.
  exact (IsLocalization.AtPrime.isUnit_to_map_iff W' r (e₁ x)).mp hx
    (hr.ge ((mem_maximalIdeal x).mpr hxu))

/-- Let `e : V →+* W` be an injective local homomorphism from a domain `V` of Krull dimension at
most one, such as a valuation domain of rank at most one, to a local ring `W`. Then there is a
homomorphism `g : W →+* W'` to a valuation domain of Krull dimension at most one such that
`g ∘ e` is again injective and local. -/
theorem exists_krullDimLE_one_injective_isLocalHom_comp {V : Type*} [CommRing V] [IsDomain V]
    [Ring.KrullDimLE 1 V] {W : Type u} [CommRing W] [IsLocalRing W] (e : V →+* W)
    (he : Function.Injective e) [IsLocalHom e] :
    ∃ (W' : Type u) (_ : CommRing W') (_ : IsDomain W') (_ : ValuationRing W')
      (_ : Ring.KrullDimLE 1 W') (g : W →+* W'),
      Function.Injective (g.comp e) ∧ IsLocalHom (g.comp e) := by
  by_cases hV : ∃ t : V, t ≠ 0 ∧ ¬IsUnit t
  swap
  · push Not at hV
    exact exists_krullDimLE_one_injective_isLocalHom_comp_of_forall_isUnit e hV
  obtain ⟨t, ht0, ht⟩ := hV
  have : IsLocalRing V := e.domain_isLocalRing
  -- Some prime `P` of `W` lies over `0`; dominate the pair `P ⊆ maximalIdeal W` by a valuation
  -- domain `W₁`, and then cut `W₁` down to rank at most one.
  obtain ⟨P, _, hP⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := e) ⊥).mp
    (by rw [Ideal.map_bot, Ideal.comap_bot_of_injective e he])
  let := e.toAlgebra
  obtain ⟨W₁, _, _, _, g₁, hg₁, _⟩ := TauCeti.exists_valuationRing_of_isPrime_le (V := V)
    (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hP (maximalIdeal_comap e)
  obtain ⟨W', i₁, i₂, i₃, i₄, g, hg, hg'⟩ :=
    exists_krullDimLE_one_injective_isLocalHom_comp_of_ne_zero (g₁.comp e) hg₁ ht0 ht
  exact ⟨W', i₁, i₂, i₃, i₄, g.comp g₁, hg, hg'⟩

end RingHom
