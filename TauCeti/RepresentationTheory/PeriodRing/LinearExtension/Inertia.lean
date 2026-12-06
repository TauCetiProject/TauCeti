/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.PeriodRing.Filter
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.RepresentationTheory.PeriodRing.Descent

/-!
# Inertia criteria and descent for linear extensions on filter-based period invariants

For a representation `ρ` of `G` on an `F`-vector space `V`, a period ring `B`, a subring `E` of
invariant scalars, and a filter `l : Filter G`, we establish the inertia criteria for `B`-linear
endomorphisms `β : Module.End B (B ⊗[F] V)` agreeing with `ρ.periodAction B s` on `D_{B, l}(V)`:

* `Representation.eq_one_of_periodComparison_surjective`: global `B`-admissibility forces `β = 1`.
* `Representation.eventually_eq_one_of_periodComparisonFilter_surjective` and
  `Representation.eventually_eq_one_of_periodComparisonFilter_surjective_of_commute`:
  `B`-admissibility along `l` with finiteness over `B` or a commuting ring `R` forces `β = 1` for
  `l`-almost all `g`.
* `Representation.periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia` and
  `Representation.periodComparison_surjective_iff_forall_eq_one_of_inertia`: under finite-index
  Galois descent along `I ◁ G` and `L ⊆ B`, global `B`-admissibility is equivalent to `β s = 1`
  for all `s ∈ j⁻¹(I)`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009),
  Chapter 5.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsCrystalline.linearFrob_eq_one`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`,
  `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`).
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F B E V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

section Monoid

variable {G : Type*} [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- If `ρ` is globally `B`-admissible, then any `B`-linear endomorphism of `B ⊗[F] V` agreeing with
`ρ.periodAction B s` on `D_{B, l}(V)` is the identity. -/
theorem eq_one_of_periodComparison_surjective (ρ : Representation F G V) (l : Filter G) (s : G)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) {β : Module.End B (B ⊗[F] V)}
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B s x) : β = 1 :=
  ρ.ext_of_periodComparison_surjective hsurj fun x ↦ by
    have hx : (x : B ⊗[F] V) ∈ ρ.periodInvariantsFilter B E l :=
      ρ.periodInvariantsFilter_antitone le_top
        ((ρ.periodInvariantsFilter_top (B := B) (E := E)).symm ▸ x.property)
    rw [hβ x hx, (mem_periodInvariants_iff ρ).mp x.property s, one_apply_eq_self]

/-- If `ρ` is `B`-admissible along `l` and `B ⊗[F] V` is finitely generated over `B`, then for
`l`-almost all `g`, every `B`-linear endomorphism of `B ⊗[F] V` agreeing with `ρ.periodAction B g`
on `D_{B, l}(V)` equals `1`. -/
theorem eventually_eq_one_of_periodComparisonFilter_surjective [Module.Finite B (B ⊗[F] V)]
    (ρ : Representation F G V) (l : Filter G)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) → β = 1 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := B ⊗[F] V)
  have hspan : Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) = ⊤ :=
    (ρ.range_periodComparisonFilter l).symm.trans (LinearMap.range_eq_top.mpr hsurj)
  choose D hDsub hDy using fun y : S ↦
    Submodule.mem_span_finite_of_mem_span (hspan.symm ▸ Submodule.mem_top (x := (y : B ⊗[F] V)))
  let U : Finset (B ⊗[F] V) := Finset.univ.biUnion D
  have hUsub : ∀ d ∈ U, d ∈ ρ.periodInvariantsFilter B E l := fun d hd ↦
    let ⟨y, _, hdy⟩ := Finset.mem_biUnion.mp hd; hDsub y hdy
  have hUspan : Submodule.span B (U : Set (B ⊗[F] V)) = ⊤ :=
    eq_top_iff.mpr <| hS ▸ Submodule.span_le.mpr fun y hy ↦ Submodule.span_mono
      (fun d hd ↦ Finset.mem_biUnion.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, hd⟩) (hDy ⟨y, hy⟩)
  have hfix : ∀ᶠ g in l, ∀ d ∈ U, ρ.periodAction B g d = d := (Filter.eventually_all_finset U).mpr
    fun d hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hUsub d hd)
  filter_upwards [hfix] with g hg β hβ
  exact LinearMap.ext_on hUspan fun d hd ↦ by rw [hβ d (hUsub d hd), hg d hd, one_apply_eq_self]

/-- If `ρ` is `B`-admissible along `l` and `V` is finitely generated over a commuting coefficient
ring `R`, then for `l`-almost all `g`, every `B`-linear endomorphism of `B ⊗[F] V` commuting with
the `R`-action on `V` and agreeing with `ρ.periodAction B g` on `D_{B, l}(V)` equals `1`. -/
theorem eventually_eq_one_of_periodComparisonFilter_surjective_of_commute {R : Type*} [Semiring R]
    [Module R V] [SMulCommClass R F V] [Module.Finite R V] (ρ : Representation F G V)
    (l : Filter G) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ r : R, Commute ((DistribSMul.toLinearMap F V r).baseChange B) β) →
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) → β = 1 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := V)
  have hspan : Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) = ⊤ :=
    (ρ.range_periodComparisonFilter l).symm.trans (LinearMap.range_eq_top.mpr hsurj)
  choose D hDsub hDv using fun v : S ↦ Submodule.mem_span_finite_of_mem_span
    (hspan.symm ▸ Submodule.mem_top (x := (1 : B) ⊗ₜ[F] v.val))
  let U : Finset (B ⊗[F] V) := Finset.univ.biUnion D
  have hUsub : ∀ d ∈ U, d ∈ ρ.periodInvariantsFilter B E l := fun d hd ↦
    let ⟨v, _, hdv⟩ := Finset.mem_biUnion.mp hd; hDsub v hdv
  have hfix : ∀ᶠ g in l, ∀ d ∈ U, ρ.periodAction B g d = d := (Filter.eventually_all_finset U).mpr
    fun d hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp (hUsub d hd)
  filter_upwards [hfix] with g hg β hcomm hβ
  have hgen (v : S) : β ((1 : B) ⊗ₜ[F] (v : V)) = (1 : B) ⊗ₜ[F] (v : V) :=
    Submodule.span_induction (fun d hd ↦ by
      have hdU : d ∈ U := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hd⟩
      rw [hβ d (hUsub d hdU), hg d hdU]) (map_zero β)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy]) (fun _ _ _ hx ↦ by rw [map_smul, hx]) (hDv v)
  refine LinearMap.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul b x =>
    have hx : x ∈ Submodule.span R (S : Set V) := hS.symm ▸ Submodule.mem_top
    have h1 : β ((1 : B) ⊗ₜ[F] x) = (1 : B) ⊗ₜ[F] x :=
      Submodule.span_induction (fun v hv ↦ hgen ⟨v, hv⟩) (by simp)
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [tmul_add, map_add, hx₁, hx₂])
        (fun r x₁ _ hx₁ ↦ by
          have hc := LinearMap.congr_fun (hcomm r).eq ((1 : B) ⊗ₜ[F] x₁)
          simpa only [mul_apply_eq_comp, LinearMap.baseChange_tmul,
            DistribSMul.toLinearMap_apply, hx₁] using hc.symm) hx
    rw [← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul, h1, one_apply_eq_self]
  | add _ _ hx hy => rw [map_add, hx, hy, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self]

end Monoid

section Descent

variable {Γ G L : Type*} [Group Γ] [Group G] [MulSemiringAction Γ B] [SMulCommClass Γ F B]
  [SMulCommClass Γ E B] [Field L] [Algebra L B] [SMulCommClass F L B] [MulDistribMulAction G L]

/-- **Crystalline descent from inertia for filter-based period invariants.** If `ρ` is
`B`-admissible along a filter `l` whose members project under `j : Γ →* G` to sets containing
finite-index Galois-descent subgroups `V'` alongside `I ◁ G`, and every `s ∈ j⁻¹(I)` fixes
`D_{B, l}(V)` pointwise, then `ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
    (ρ : Representation F Γ V) (j : Γ →* G) (I : Subgroup G) [I.Normal] (l : Filter Γ)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hl : ∀ S ∈ l, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧ (V' : Set G) ⊆ j '' S)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (hI : ∀ s : Γ, j s ∈ I → ∀ x ∈ ρ.periodInvariantsFilter B E l, ρ.periodAction B s x = x) :
    Function.Surjective (ρ.periodComparison B E) :=
  periodComparison_surjective_of_normal_fixing E ρ j I hL
    ((ρ.range_periodComparisonFilter l).symm.trans (LinearMap.range_eq_top.mpr hsurj))
    (fun x hx g hg ↦ hI g hg x hx) fun x hx ↦
      let ⟨V', hfin, hU, hsub⟩ :=
        hl {t : Γ | ρ.periodAction B t x = x} ((mem_periodInvariantsFilter_iff ρ l).mp hx)
      ⟨V', hfin, hU, fun _ hv ↦ hsub hv⟩

/-- **Inertia criterion for global `B`-admissibility.** Under the hypotheses of
`periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia`, if `β s hs` is a
`B`-linear extension of `ρ.periodAction B s` on `D_{B, l}(V)` for every `s` with `j s ∈ I`, then
`ρ.periodComparison B E` is surjective if and only if `β s hs = 1` for all such `s`. -/
theorem periodComparison_surjective_iff_forall_eq_one_of_inertia
    (ρ : Representation F Γ V) (j : Γ →* G) (I : Subgroup G) [I.Normal] (l : Filter Γ)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hl : ∀ S ∈ l, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧ (V' : Set G) ⊆ j '' S)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (β : (s : Γ) → j s ∈ I → Module.End B (B ⊗[F] V))
    (hβ : ∀ (s : Γ) (hs : j s ∈ I), ∀ x ∈ ρ.periodInvariantsFilter B E l,
      β s hs x = ρ.periodAction B s x) :
    Function.Surjective (ρ.periodComparison B E) ↔ ∀ (s : Γ) (hs : j s ∈ I), β s hs = 1 :=
  ⟨fun hglob s hs ↦ ρ.eq_one_of_periodComparison_surjective l s hglob (hβ s hs),
    fun h1 ↦ periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
      ρ j I l hL hl hsurj fun s hs x hx ↦ by rw [← hβ s hs x hx, h1 s hs, one_apply_eq_self]⟩

end Descent

end Representation
