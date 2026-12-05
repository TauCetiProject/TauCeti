/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex
import TauCeti.RepresentationTheory.PeriodRing.Restrict

/-!
# Galois descent for period invariants and admissibility

For a commutative `F`-algebra `B` with a `Γ`-action by `F`-algebra automorphisms, a homomorphism
`j : Γ →* G`, and a field `L` of scalars in `B` with a compatible `G`-action, finite-index
semilinear Galois descent (`TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`) shows that
every vector in `B ⊗[F] V` fixed by `j⁻¹(U)` (for `U ≤ G` with `[Γ : j⁻¹(U)] < ∞` and
`fixingSubgroup G (L^U) ≤ U`) lies in the `L`-span of `D_B(V)`. Consequently, surjectivity and
(for regular period rings) bijectivity of Fontaine's comparison map descend from `j⁻¹(U)` to `Γ`,
while surjectivity also follows from a `B`-spanning set of `j⁻¹(I)`-fixed vectors (`I ◁ G`) whose
stabilizers cover subgroups `V' ≤ G` with `I ⊔ V'` satisfying the finite-index Galois condition.

## Main results

* `Representation.periodRepresentation_smul_of_algebraMap`
* `Representation.mem_span_periodInvariants_of_finiteIndex`
* `Representation.periodComparison_surjective_of_finiteIndex`,
  `Representation.periodComparison_bijective_iff_comp_subtype_of_finiteIndex`
* `Representation.periodAction_eq_self_of_mem_sup_of_normal`,
  `Representation.periodComparison_surjective_of_normal_fixing`

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean`
  (`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`), generalized to arbitrary
  period rings and finite-index Galois subgroups.
-/

public section

open TensorProduct
open scoped TensorProduct

namespace Representation

variable {F Γ B V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]

section Monoid
variable {G : Type*} [Monoid Γ] [MulSemiringAction Γ B] [SMulCommClass Γ F B]

/-- `periodRepresentation` is semilinear over a scalar ring `L` of `B` along `j : Γ →* G`. -/
theorem periodRepresentation_smul_of_algebraMap {L : Type*} [Monoid G] [CommSemiring L]
    [Algebra L B] [SMulCommClass F L B] [SMul G L] (ρ : Representation F Γ V) (j : Γ →* G)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (g : Γ) (a : L) (y : B ⊗[F] V) :
    ρ.periodRepresentation B g (a • y) = (j g • a) • ρ.periodRepresentation B g y := by
  rw [← algebraMap_smul B a y, ρ.periodRepresentation_smul g, hL, algebraMap_smul]

/-- If `I ◁ G` is normal, `x` is fixed by `j⁻¹(I)`, and every element of `V' ≤ G` lifts along `j`
to an element of `Γ` fixing `x`, then `x` is fixed by `j⁻¹(I ⊔ V')`. -/
theorem periodAction_eq_self_of_mem_sup_of_normal [Group G] (ρ : Representation F Γ V)
    (j : Γ →* G) {I V' : Subgroup G} [I.Normal] {x : B ⊗[F] V}
    (hI : ∀ g : Γ, j g ∈ I → ρ.periodAction B g x = x)
    (hV : ∀ v ∈ V', ∃ t : Γ, ρ.periodAction B t x = x ∧ j t = v)
    {g : Γ} (hg : j g ∈ I ⊔ V') : ρ.periodAction B g x = x := by
  obtain ⟨i, hi, v, hv, h_eq⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  obtain ⟨t, ht, hjt⟩ := hV v⁻¹ (V'.inv_mem hv)
  have hgt : j (g * t) ∈ I := by simpa [map_mul, ← h_eq, hjt] using hi
  calc ρ.periodAction B g x = ρ.periodAction B g (ρ.periodAction B t x) := by rw [ht]
    _ = ρ.periodAction B (g * t) x := (ρ.periodAction_mul_apply g t x).symm
    _ = x := hI _ hgt

end Monoid

section Descent
variable {G L : Type*} [Group Γ] [Group G] [MulSemiringAction Γ B] [SMulCommClass Γ F B]
  [Field L] [Algebra L B] [SMulCommClass F L B] [MulDistribMulAction G L]
variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

/-- **Finite-index Galois descent for period invariants.** Every element of `B ⊗[F] V` fixed by
`j⁻¹(U)` lies in the `L`-span of `D_B(V)`. -/
theorem mem_span_periodInvariants_of_finiteIndex (ρ : Representation F Γ V) (j : Γ →* G)
    (U : Subgroup G) [(U.comap j).FiniteIndex]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U)
    {x : B ⊗[F] V} (hx : ∀ g : Γ, j g ∈ U → ρ.periodAction B g x = x) :
    x ∈ Submodule.span L (ρ.periodInvariants B E : Set (B ⊗[F] V)) := by
  rw [← ρ.coe_invariants_periodRepresentation B E]
  exact TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex (k := F)
    (τ := ρ.periodRepresentation B) j U hU
    (periodRepresentation_smul_of_algebraMap ρ j hL)
    (fun g hg ↦ (ρ.periodRepresentation_apply g x).trans (hx g hg))

/-- **Finite-index Galois descent of surjectivity of Fontaine's comparison map.** If
`[Γ : j⁻¹(U)] < ∞`, `fixingSubgroup G (L^U) ≤ U`, the `Γ`-action on `B` is compatible with the
`G`-action on `L` along `j`, and the comparison map of the restriction of `ρ` to `j⁻¹(U)` is
surjective, then `ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_finiteIndex (ρ : Representation F Γ V) (E' : Type*)
    [CommSemiring E'] [Algebra E' B] [SMulCommClass F E' B] (j : Γ →* G) (U : Subgroup G)
    [(U.comap j).FiniteIndex] [SMulCommClass (U.comap j) E' B]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U)
    (hsurj : Function.Surjective (periodComparison B (ρ.comp (U.comap j).subtype) E')) :
    Function.Surjective (ρ.periodComparison B E) := by
  rw [periodComparison_surjective_iff_span_eq_top, eq_top_iff,
    ← (periodComparison_surjective_iff_span_eq_top B _ E').mp hsurj, Submodule.span_le]
  intro x hx
  refine Submodule.span_subset_span L B _
    (mem_span_periodInvariants_of_finiteIndex E ρ j U hL hU fun g hg ↦ ?_)
  have hfix := (mem_periodInvariants_iff (ρ.comp (U.comap j).subtype)).mp hx ⟨g, hg⟩
  rwa [periodAction_comp ρ (U.comap j).subtype (fun _ _ ↦ rfl)] at hfix

/-- **Equivalence of admissibility under a finite-index Galois subgroup.** When `B` is regular for
both `Γ` and `j⁻¹(U)`, `ρ` is `B`-admissible iff its restriction to `j⁻¹(U)` is `B`-admissible. -/
theorem periodComparison_bijective_iff_comp_subtype_of_finiteIndex {E E' : Type*}
    [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]
    [Field E'] [Algebra E' B] [SMulCommClass F E' B] (ρ : Representation F Γ V) (j : Γ →* G)
    (U : Subgroup G) [(U.comap j).FiniteIndex] [SMulCommClass (U.comap j) E' B]
    (h : TauCeti.IsRegularPeriodRing F E Γ B)
    (h' : TauCeti.IsRegularPeriodRing F E' (U.comap j) B)
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    (hU : fixingSubgroup G (MulAction.fixedPoints U L) ≤ U) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Bijective (periodComparison B (ρ.comp (U.comap j).subtype) E') :=
  ⟨fun hbij ↦
      periodComparison_bijective_comp ρ (U.comap j).subtype (fun _ _ ↦ rfl) E h' hbij.surjective,
    fun hbij ↦ ⟨ρ.periodComparison_injective h,
      periodComparison_surjective_of_finiteIndex E ρ E' j U hL hU hbij.surjective⟩⟩

/-- **Descent of surjectivity of Fontaine's comparison map from a normal subgroup.** If `I ◁ G` is
normal and `S` spans `B ⊗[F] V` over `B`, with every `x ∈ S` fixed by `j⁻¹(I)` and admitting
`V' ≤ G` whose elements lift to `x`-fixing elements of `Γ` with `I ⊔ V'` satisfying the
finite-index Galois condition, then `ρ.periodComparison B E` is surjective. -/
theorem periodComparison_surjective_of_normal_fixing (ρ : Representation F Γ V) (j : Γ →* G)
    (I : Subgroup G) [I.Normal]
    (hL : ∀ (g : Γ) (a : L), g • algebraMap L B a = algebraMap L B (j g • a))
    {S : Set (B ⊗[F] V)} (hS : Submodule.span B S = ⊤)
    (hI : ∀ x ∈ S, ∀ g : Γ, j g ∈ I → ρ.periodAction B g x = x)
    (hV : ∀ x ∈ S, ∃ V' : Subgroup G, ((I ⊔ V').comap j).FiniteIndex ∧
      fixingSubgroup G (MulAction.fixedPoints ↥(I ⊔ V') L) ≤ I ⊔ V' ∧
      ∀ v ∈ V', ∃ t : Γ, ρ.periodAction B t x = x ∧ j t = v) :
    Function.Surjective (ρ.periodComparison B E) := by
  rw [periodComparison_surjective_iff_span_eq_top, eq_top_iff, ← hS, Submodule.span_le]
  intro x hx
  obtain ⟨V', hfin, hU, hVx⟩ := hV x hx
  exact Submodule.span_subset_span L B _
    (mem_span_periodInvariants_of_finiteIndex E ρ j (I ⊔ V') hL hU
      (fun g hg ↦ periodAction_eq_self_of_mem_sup_of_normal ρ j (hI x hx) hVx hg))

end Descent

end Representation
