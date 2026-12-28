/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.FieldTheory.Finite.Valuation
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
import TauCeti.RingTheory.Valuation.ValuativeRel.Henselian

/-!
# Ring isomorphisms and valuative relations on fields

A ring homomorphism between valued fields need not respect the valuations. This file records two
situations in which it does so automatically.

* On a finite field there is only one valuative relation, the trivial one.
* By F. K. Schmidt's theorem, a field that is Henselian for a nontrivial archimedean valuation has,
  up to equivalence, no other nontrivial discrete archimedean valuation.

It also constructs the isomorphism of residue fields induced by a ring isomorphism that does respect
the valuative relations.

## Main definitions

* `RingEquiv.residueFieldEquivOfVleIff`: the isomorphism `𝓀[K] ≃+* 𝓀[L]` induced by `e : K ≃+* L`
  with `e x ≤ᵥ e y ↔ x ≤ᵥ y`.

## Main results

* `ValuativeRel.eq_trivialRel_of_finite`, `ValuativeRel.subsingleton_of_finite` and
  `ValuativeRel.not_isNontrivial_of_finite`: the only valuative relation on a finite field is the
  trivial one.
* `RingHom.map_vle_map_iff_of_finite`: ring homomorphisms out of a finite field preserve and reflect
  the valuative relations.
* `RingEquiv.map_vle_map_iff_of_henselianRing`: so do ring isomorphisms from a Henselian field with
  nontrivial archimedean valuation onto a field with nontrivial discrete archimedean valuation.

## References

* F. K. Schmidt, *Mehrfach perfekte Körper*, Math. Ann. 108 (1933), 1–25.
-/

public section

open ValuativeRel IsLocalRing

namespace ValuativeRel

/-- Every valuative relation on a finite field is the trivial one: the nonzero elements are roots of
unity, so they all have valuation one. -/
theorem eq_trivialRel_of_finite {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (v : ValuativeRel K) : v = trivialRel := by
  have h : (1 : Valuation K (ValueGroupWithZero K)).Compatible := ⟨fun x y ↦ by
    have h1 (z : K) : valuation K z = (1 : Valuation K (ValueGroupWithZero K)) z := by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · exact (FiniteField.valuation_algebraMap_eq_one (valuation K) z hz).trans
          (Valuation.one_apply_of_ne_zero hz).symm
    rw [(valuation K).vle_iff_le, h1, h1]⟩
  exact eq_trivialRel_of_compatible_one (Γ := ValueGroupWithZero K)

/-- A finite field carries at most one valuative relation. -/
instance subsingleton_of_finite (K : Type*) [Field K] [Finite K] : Subsingleton (ValuativeRel K) :=
  by classical exact ⟨fun v w ↦ v.eq_trivialRel_of_finite.trans w.eq_trivialRel_of_finite.symm⟩

/-- The valuative relation of a finite field is trivial. -/
theorem not_isNontrivial_of_finite (K : Type*) [Field K] [ValuativeRel K] [Finite K] :
    ¬ IsNontrivial K := fun _ ↦ by
  obtain ⟨x, hx, hx1⟩ := (inferInstance : (valuation K).IsNontrivial).exists_val_nontrivial
  exact hx1 (FiniteField.valuation_algebraMap_eq_one (valuation K) x
    ((valuation K).ne_zero_iff.1 hx))

end ValuativeRel

/-- A ring homomorphism out of a finite field preserves and reflects the valuative relations,
because the finite field has only one. -/
theorem RingHom.map_vle_map_iff_of_finite {K R : Type*} [Field K] [ValuativeRel K]
    [_root_.Finite K] [Semiring R] [ValuativeRel R] (f : K →+* R) (x y : K) :
    f x ≤ᵥ f y ↔ x ≤ᵥ y := by
  rw [← ValuativeRel.comap_vle f, Subsingleton.elim (ValuativeRel.comap f _)]

namespace RingEquiv

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]

/-- A ring isomorphism from a Henselian field with nontrivial archimedean valuation onto a field
with nontrivial discrete archimedean valuation preserves and reflects the valuative relations. -/
theorem map_vle_map_iff_of_henselianRing [HenselianRing 𝒪[K] 𝓂[K]] [IsNontrivial K]
    [MulArchimedean (ValueGroupWithZero K)] [IsDiscrete L] [IsNontrivial L]
    [MulArchimedean (ValueGroupWithZero L)] (e : K ≃+* L) (x y : K) :
    e x ≤ᵥ e y ↔ x ≤ᵥ y := by
  have hnt : ((valuation L).comap (e : K →+* L)).IsNontrivial := by
    obtain ⟨x, hx, hx1⟩ := (inferInstance : (valuation L).IsNontrivial).exists_val_nontrivial
    exact ⟨e.symm x, by simpa using hx, by simpa using hx1⟩
  rw [(valuation L).vle_iff_le, (valuation K).vle_iff_le]
  exact (e : K →+* L).isEquiv_comap_valuation_iff_isNontrivial.2 hnt x y

/-- A ring isomorphism that preserves and reflects the valuative relations identifies the valuation
rings. -/
theorem map_mem_integer_iff_of_vle_iff (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y) {x : K} :
    e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K] := by
  simp only [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
  rw [← map_one e, he]

/-- The isomorphism of residue fields induced by a ring isomorphism of valued fields that preserves
and reflects the valuative relations. -/
noncomputable def residueFieldEquivOfVleIff (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y) :
    𝓀[K] ≃+* 𝓀[L] :=
  ResidueField.mapEquiv <|
    e.restrict 𝒪[K] 𝒪[L] fun _ ↦ (e.map_mem_integer_iff_of_vle_iff he).symm

/-- The induced isomorphism of residue fields sends the residue of `x` to the residue of `e x`. -/
@[simp]
theorem residueFieldEquivOfVleIff_residue (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y)
    (x : 𝒪[K]) :
    e.residueFieldEquivOfVleIff he (residue 𝒪[K] x) =
      residue 𝒪[L] ⟨e x, (e.map_mem_integer_iff_of_vle_iff he).2 x.property⟩ :=
  (rfl)

end RingEquiv
