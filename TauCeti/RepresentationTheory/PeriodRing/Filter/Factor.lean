/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.RepresentationTheory.BaseChange

/-!
# Factoring period-admissible representations through a quotient homomorphism

If a subgroup `H ≤ Γ` acts trivially on a nontrivial period ring `B` over a field `F`, and a
representation `ρ : Representation F Γ V` is admissible along a filter `l` on `Γ` with
`𝓟 (H : Set Γ) ≤ l` (for example, the pullback of `𝓝 1` along `j : Γ → G_p` for a group over `G_p`
with `H = j.ker`), then `H ≤ ρ.ker`
(`Representation.subgroup_le_ker_of_periodComparisonFilter_surjective`).

Consequently, when `j : Γ →* G` is a surjective group homomorphism compatible with the action on
`B` and `𝓟 (j.ker : Set Γ) ≤ l`, `ρ` factors through `j` as `ρ'.comp j` (uniquely by
`MonoidHom.existsUnique_comp_eq_iff_ker_le`) with `ρ'` admissible along `l.map j`. The same holds
globally (`l = ⊤`) for `periodComparison`.

## Main results

* `Representation.subgroup_le_ker_of_periodComparisonFilter_surjective`: filter admissibility along
  `l ≥ 𝓟 (H : Set Γ)` forces `H ≤ ρ.ker` when `H` acts trivially on `B`.
* `Representation.subgroup_le_ker_of_periodComparison_surjective`: global (`periodComparison`)
  specialization.
* `Representation.exists_comp_eq_and_periodComparisonFilter_surjective`: factorization
  `ρ = ρ'.comp j` through a surjective `j : Γ →* G` together with admissibility of `ρ'` along
  `l.map j`.
* `Representation.exists_comp_eq_and_periodComparison_surjective`: global (`periodComparison`)
  factorization together with surjectivity of `ρ'.periodComparison B E`.

## Provenance

Original formalization with no external formal source; formalizes the kernel-vanishing and
factorization step for admissible representations of a group over `G_p` in the
`Representation.periodComparisonFilter` and `Representation.periodComparison` framework.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
-/

public section

open Filter Module TensorProduct
open scoped Filter TensorProduct

namespace Representation

variable {F Γ V : Type*} [Field F] [Group Γ] [AddCommGroup V] [Module F V]
  (B E : Type*) [CommRing B] [Algebra F B] [Nontrivial B] [MulSemiringAction Γ B]
  [SMulCommClass Γ F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

/-- If `H : Subgroup Γ` acts trivially on a nontrivial period ring `B`, `𝓟 (H : Set Γ) ≤ l`, and
`ρ` is admissible along `l`, then `H ≤ ρ.ker`. -/
theorem subgroup_le_ker_of_periodComparisonFilter_surjective (ρ : Representation F Γ V)
    (H : Subgroup Γ) (hB : ∀ g ∈ H, ∀ b : B, g • b = b) {l : Filter Γ}
    (hl : 𝓟 (H : Set Γ) ≤ l) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    H ≤ ρ.ker := fun g hg ↦
  (Representation.ker_baseChange B ρ).le <| by
    rw [MonoidHom.mem_ker, Representation.baseChange_apply]
    exact baseChange_eq_id_of_periodAction_eq_on_spanning ρ (hB g hg)
      ((periodComparisonFilter_surjective_iff_span_eq_top ρ l).mp hsurj)
      (fun _ hx ↦ (mem_periodInvariantsFilter_iff ρ l).mp hx |>.filter_mono hl hg)

/-- Global (`periodComparison`) specialization of
`subgroup_le_ker_of_periodComparisonFilter_surjective`: if `H : Subgroup Γ` acts trivially on `B`
and `ρ.periodComparison B E` is surjective, then `H ≤ ρ.ker`. -/
theorem subgroup_le_ker_of_periodComparison_surjective (ρ : Representation F Γ V)
    (H : Subgroup Γ) (hB : ∀ g ∈ H, ∀ b : B, g • b = b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    H ≤ ρ.ker :=
  subgroup_le_ker_of_periodComparisonFilter_surjective B E ρ H hB le_top
    ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)

section Factor

variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]

/-- Under a surjective `j : Γ →* G` compatible with the action on a nontrivial period ring `B`,
a representation `ρ` admissible along `l ≥ 𝓟 (j.ker)` factors as `ρ'.comp j` with `ρ'`
admissible along `l.map j`. -/
theorem exists_comp_eq_and_periodComparisonFilter_surjective (ρ : Representation F Γ V)
    (j : Γ →* G) (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    {l : Filter Γ} (hl : 𝓟 (j.ker : Set Γ) ≤ l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparisonFilter B E (l.map j)) := by
  have hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b := fun g hg b ↦ by
    rw [hj_smul, hg, one_smul]
  have hker : j.ker ≤ ρ.ker :=
    subgroup_le_ker_of_periodComparisonFilter_surjective B E ρ j.ker hB hl hsurj
  obtain ⟨ρ', hρ', -⟩ := (MonoidHom.existsUnique_comp_eq_iff_ker_le ρ j hj_surj).mpr hker
  refine ⟨ρ', hρ', (periodComparisonFilter_surjective_comp_iff ρ' j hj_smul l).mp ?_⟩
  rwa [hρ']

/-- Global (`periodComparison`) specialization of
`exists_comp_eq_and_periodComparisonFilter_surjective`: `ρ` factors as `ρ'.comp j` with
`ρ'.periodComparison B E` surjective. -/
theorem exists_comp_eq_and_periodComparison_surjective (ρ : Representation F Γ V) (j : Γ →* G)
    (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparison B E) := by
  obtain ⟨ρ', hρ', hsurj'⟩ := exists_comp_eq_and_periodComparisonFilter_surjective B E ρ j hj_surj
    hj_smul le_top ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)
  rw [Filter.map_top, hj_surj.range_eq, Filter.principal_univ,
    periodComparisonFilter_surjective_top_iff] at hsurj'
  exact ⟨ρ', hρ', hsurj'⟩

end Factor

end Representation
