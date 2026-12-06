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
endomorphisms `β : Module.End B (B ⊗[F] V)` agreeing with `ρ.periodAction B s` on period
invariants:

* `Representation.eq_one_of_periodComparison_surjective`: global `B`-admissibility forces `β = 1`
  whenever `β` agrees with `ρ.periodAction B s` on `D_B(V)`.
* `Representation.eventually_forall_apply_eq_of_periodComparisonFilter_surjective`,
  `Representation.eventually_eq_one_of_periodComparisonFilter_surjective`, and
  `Representation.eventually_eq_one_of_periodComparisonFilter_surjective_of_commute`:
  `B`-admissibility along `l` fixes any finite set of tensors for `l`-almost all `g`, and with
  finiteness over `B` or a commuting ring `R` forces `β = 1` for `l`-almost all `g`.
* `Representation.periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia` and
  `Representation.periodComparison_surjective_iff_forall_eq_one_of_inertia`: if `ρ` is
  `B`-admissible along `l` and `l` satisfies finite-index Galois descent along `I ◁ G` and
  `L ⊆ B`, then global `B`-admissibility is equivalent to `β s = 1` for all `s ∈ j⁻¹(I)`.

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

/-- If `ρ.periodComparisonFilter B E l` is surjective, then `D_{B, l}(V)` spans `B ⊗[F] V` over
`B`. -/
theorem span_periodInvariantsFilter_eq_top (ρ : Representation F G V) (l : Filter G)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) = ⊤ :=
  (ρ.range_periodComparisonFilter l).symm.trans (LinearMap.range_eq_top.mpr hsurj)

/-- If `ρ` is globally `B`-admissible, then any `B`-linear endomorphism of `B ⊗[F] V` agreeing with
`ρ.periodAction B s` on `D_B(V)` is the identity. -/
theorem eq_one_of_periodComparison_surjective (ρ : Representation F G V) (s : G)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) {β : Module.End B (B ⊗[F] V)}
    (hβ : ∀ x ∈ ρ.periodInvariants B E, β x = ρ.periodAction B s x) : β = 1 :=
  ρ.ext_of_periodComparison_surjective hsurj fun x ↦ by
    rw [hβ x x.property, (mem_periodInvariants_iff ρ).mp x.property s, one_apply_eq_self]

/-- If `ρ` is `B`-admissible along `l` and `T` is any finite set of tensors in `B ⊗[F] V`, then
for `l`-almost all `g`, every `B`-linear endomorphism agreeing with `ρ.periodAction B g` on
`D_{B, l}(V)` fixes every element of `T`. -/
theorem eventually_forall_apply_eq_of_periodComparisonFilter_surjective (ρ : Representation F G V)
    (l : Filter G) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (T : Finset (B ⊗[F] V)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) →
        ∀ t ∈ T, β t = t := by
  have hspan := ρ.span_periodInvariantsFilter_eq_top l hsurj
  obtain ⟨U, hUsub, hTU⟩ := Submodule.subset_span_finite_of_subset_span
    (s := (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V))) (t := T)
    (by rw [hspan]; exact fun _ _ ↦ Submodule.mem_top)
  have hfix : ∀ᶠ g in l, ∀ d ∈ U, ρ.periodAction B g d = d :=
    (Filter.eventually_all_finset U).mpr fun d hd ↦
      (mem_periodInvariantsFilter_iff ρ l).mp (hUsub hd)
  filter_upwards [hfix] with g hg β hβ t ht
  exact Submodule.span_induction (fun d hd ↦ by rw [hβ d (hUsub hd), hg d hd])
    (map_zero β) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun _ _ _ hx ↦ by rw [map_smul, hx]) (hTU ht)

/-- If `ρ` is `B`-admissible along `l` and `B ⊗[F] V` is finitely generated over `B`, then for
`l`-almost all `g`, every `B`-linear endomorphism of `B ⊗[F] V` agreeing with `ρ.periodAction B g`
on `D_{B, l}(V)` equals `1`. -/
theorem eventually_eq_one_of_periodComparisonFilter_surjective [Module.Finite B (B ⊗[F] V)]
    (ρ : Representation F G V) (l : Filter G)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) → β = 1 := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B) (M := B ⊗[F] V)
  filter_upwards [ρ.eventually_forall_apply_eq_of_periodComparisonFilter_surjective l hsurj S]
    with g hg β hβ
  exact LinearMap.ext_on hS fun s hs ↦ by rw [hg β hβ s hs, one_apply_eq_self]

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
  filter_upwards [ρ.eventually_forall_apply_eq_of_periodComparisonFilter_surjective l hsurj
    (S.image ((1 : B) ⊗ₜ[F] ·))] with g hg β hcomm hβ
  refine LinearMap.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul b x =>
    have hx : x ∈ Submodule.span R (S : Set V) := hS.symm ▸ Submodule.mem_top
    have h1 : β ((1 : B) ⊗ₜ[F] x) = (1 : B) ⊗ₜ[F] x :=
      Submodule.span_induction
        (fun v hv ↦ hg β hβ _ (Finset.mem_image_of_mem _ hv)) (by simp)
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
    (ρ.span_periodInvariantsFilter_eq_top l hsurj)
    (fun x hx g hg ↦ hI g hg x hx) fun x hx ↦
      let ⟨V', hfin, hU, hsub⟩ :=
        hl {t : Γ | ρ.periodAction B t x = x} ((mem_periodInvariantsFilter_iff ρ l).mp hx)
      ⟨V', hfin, hU, fun _ hv ↦ hsub hv⟩

/-- **Inertia criterion for global `B`-admissibility.** Assuming `hL`, finite-index Galois descent
`hl` along `I ◁ G` and `L ⊆ B`, and `B`-admissibility along `l` (`hsurj`), if `β s hs` is a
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
  ⟨fun hglob s hs ↦ ρ.eq_one_of_periodComparison_surjective s hglob fun x hx ↦
      hβ s hs x (ρ.periodInvariantsFilter_antitone le_top
        ((ρ.periodInvariantsFilter_top (B := B) (E := E)).symm ▸ hx)),
    fun h1 ↦ periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
      ρ j I l hL hl hsurj fun s hs x hx ↦ by rw [← hβ s hs x hx, h1 s hs, one_apply_eq_self]⟩

end Descent

end Representation
