/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.RepresentationTheory.PeriodRing.Descent

/-!
# Inertia criteria and descent for linear extensions on filter-based period invariants

The span criterion `Filter.eventually_eq_one_of_span_eq_top_of_commute` works over
an arbitrary commutative semiring, in particular for integral lattices.

For a representation `ρ` of `G` on an `F`-vector space `V`, a period ring `B`, a subring `E` of
invariant scalars, and a filter `l : Filter G`, we establish the inertia criteria for `B`-linear
endomorphisms `β : Module.End B (B ⊗[F] V)` agreeing with `ρ.periodAction B s` on period
invariants:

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

/-- If the elements of `D` are eventually fixed pointwise, any linear extension of the
action on `D` eventually fixes a given finite subset of its span, uniformly in the extension. -/
theorem Filter.eventually_forall_apply_eq_of_subset_span
    {B G M : Type*} [Semiring B] [AddCommMonoid M] [Module B M] {l : Filter G}
    {D : Set M} (σ : G → M → M) (hf : ∀ d ∈ D, ∀ᶠ g in l, σ g d = d)
    (T : Finset M) (hT : (T : Set M) ⊆ Submodule.span B D) :
    ∀ᶠ g in l, ∀ β : Module.End B M, (∀ d ∈ D, β d = σ g d) → ∀ t ∈ T, β t = t := by
  obtain ⟨U, hU, hTU⟩ := Submodule.subset_span_finite_of_subset_span hT
  filter_upwards [(Filter.eventually_all_finset U).mpr fun d hd ↦ hf d (hU hd)] with g hg β hβ t ht
  exact LinearMap.eqOn_span (f := β) (g := LinearMap.id)
    (fun d hd ↦ (hβ d (hU hd)).trans (hg d hd)) (hTU ht)

/-- If each vector of a spanning set is eventually fixed by an action, then
eventually every linear extension of that action commuting with a finite module's
coefficient ring is the identity. -/
theorem Filter.eventually_eq_one_of_span_eq_top_of_commute
    {A B R G V : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] [Semiring R]
    [AddCommMonoid V] [Module A V] [Module R V] [SMulCommClass R A V] [Module.Finite R V]
    {l : Filter G} {D : Set (B ⊗[A] V)} (hD : Submodule.span B D = ⊤)
    (σ : G → (B ⊗[A] V) → (B ⊗[A] V)) (hf : ∀ d ∈ D, ∀ᶠ g in l, σ g d = d) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[A] V),
      (∀ r : R, Commute ((DistribSMul.toLinearMap A V r).baseChange B) β) →
      (∀ d ∈ D, β d = σ g d) → β = 1 := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := V)
  filter_upwards [Filter.eventually_forall_apply_eq_of_subset_span (B := B) σ hf
    (S.image ((1 : B) ⊗ₜ[A] ·)) (by rw [hD]; exact fun _ _ ↦ Submodule.mem_top)]
    with g hg β hc hβ
  refine LinearMap.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul b x =>
    have hx : x ∈ Submodule.span R (S : Set V) := hS.symm ▸ Submodule.mem_top
    have h1 : β ((1 : B) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x :=
      Submodule.span_induction
        (fun v hv ↦ hg β hβ _ (Finset.mem_image_of_mem _ hv)) (by simp)
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [tmul_add, map_add, hx₁, hx₂])
        (fun r x₁ _ hx₁ ↦ by
          have hc := LinearMap.congr_fun (hc r).eq ((1 : B) ⊗ₜ[A] x₁)
          simpa only [mul_apply_eq_comp, LinearMap.baseChange_tmul,
            DistribSMul.toLinearMap_apply, hx₁] using hc.symm) hx
    rw [← mul_one b, ← smul_eq_mul, ← smul_tmul', map_smul, h1, one_apply_eq_self]
  | add _ _ hx hy => rw [map_add, hx, hy, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self]

namespace Representation

variable {F B E V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

section Monoid

variable {G : Type*} [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- If `ρ` is `B`-admissible along `l` and `T` is any finite set of tensors in `B ⊗[F] V`, then
for `l`-almost all `g`, every `B`-linear endomorphism agreeing with `ρ.periodAction B g` on
`D_{B, l}(V)` fixes every element of `T`. -/
theorem eventually_forall_apply_eq_of_periodComparisonFilter_surjective (ρ : Representation F G V)
    (l : Filter G) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (T : Finset (B ⊗[F] V)) :
    ∀ᶠ g in l, ∀ β : Module.End B (B ⊗[F] V),
      (∀ x ∈ ρ.periodInvariantsFilter B E l, β x = ρ.periodAction B g x) →
        ∀ t ∈ T, β t = t := by
  exact Filter.eventually_forall_apply_eq_of_subset_span (B := B) (fun g ↦ ρ.periodAction B g)
    (fun _ hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp hd) T
    (by rw [(ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj]
        exact fun _ _ ↦ Submodule.mem_top)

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
  exact Filter.eventually_eq_one_of_span_eq_top_of_commute (A := F) (R := R)
    ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj) (fun g ↦ ρ.periodAction B g)
    (fun _ hd ↦ (mem_periodInvariantsFilter_iff ρ l).mp hd)

end Monoid

section Descent

variable {Γ G L : Type*} [Group Γ] [Group G] [MulSemiringAction Γ B] [SMulCommClass Γ F B]
  [SMulCommClass Γ E B] [Field L] [Algebra L B] [SMulCommClass F L B] [MulDistribMulAction G L]

/-- **Galois descent from inertia for filter-based period invariants.** If `ρ` is `B`-admissible
along a filter `l` such that for every `S ∈ l` there is a subgroup `V' ≤ G` with `(I ⊔ V').comap j`
of finite index, `fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V'`, and
`(V' : Set G) ⊆ j '' S`, and every `s ∈ j⁻¹(I)` fixes `D_{B, l}(V)` pointwise, then
`ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_periodComparisonFilter_surjective_of_inertia
    (ρ : Representation F Γ V) (j : Γ →* G) (I : Subgroup G) [I.Normal] (l : Filter Γ)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hl : ∀ S ∈ l, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧ (V' : Set G) ⊆ j '' S)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    (hI : ∀ s : Γ, j s ∈ I → ∀ x ∈ ρ.periodInvariantsFilter B E l, ρ.periodAction B s x = x) :
    Function.Surjective (ρ.periodComparison B E) :=
  periodComparison_surjective_of_normal_fixing E ρ j I hL
    ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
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
