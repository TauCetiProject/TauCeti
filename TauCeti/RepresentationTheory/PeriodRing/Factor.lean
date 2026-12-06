/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Factoring period-admissible representations through a quotient homomorphism

If a group `Γ` acts on a nontrivial period ring `B` over `F` so that `j.ker` acts trivially on `B`
for a group homomorphism `j : Γ →* G`, then every `g ∈ j.ker` acts on `B ⊗[F] V` by the `B`-linear
map `1 ⊗ ρ(g)` (`Representation.periodAction_eq_baseChange_of_smul_eq`). If `g` fixes a
`B`-spanning subset of `B ⊗[F] V`, then `1 ⊗ ρ(g) = id`, and faithful flatness of `B` over `F`
forces `ρ g = 1` (`Representation.eq_one_of_periodAction_eq_on_spanning`).

Consequently, if `ρ` is admissible along a filter `l` on `Γ` with `𝓟 (j.ker : Set Γ) ≤ l` (for
example, the pullback of `𝓝 1` along `j : Γ → G_p` for a group over `G_p`), then `j.ker ≤ ρ.ker`;
when `j` is surjective, `ρ` factors uniquely as `ρ'.comp j` for a representation `ρ'` of `G`,
which is admissible along `l.map j`. The same holds globally (`l = ⊤`) for `periodComparison`.

## Main results

* `Representation.periodAction_eq_baseChange_of_smul_eq`: when `g` acts trivially on `B`,
  `ρ.periodAction B g` equals `(ρ g).baseChange B`.
* `Representation.eq_one_of_periodAction_eq_on_spanning`: an element acting trivially on `B` and
  fixing a `B`-spanning set of `B ⊗[F] V` acts trivially on `V`.
* `Representation.ker_le_ker_of_periodComparisonFilter_surjective`: filter admissibility along
  `l ≥ 𝓟 (j.ker)` forces `j.ker ≤ ρ.ker`.
* `Representation.existsUnique_comp_eq_of_periodComparisonFilter_surjective`: unique factorization
  `ρ = ρ'.comp j` through a surjective `j : Γ →* G`.
* `Representation.exists_comp_eq_and_periodComparisonFilter_surjective`: factorization together with
  admissibility of `ρ'` along `l.map j`.
* `Representation.ker_le_ker_of_periodComparison_surjective`,
  `Representation.existsUnique_comp_eq_of_periodComparison_surjective`,
  `Representation.exists_comp_eq_and_periodComparison_surjective`: global (`periodComparison`)
  specializations.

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

section TrivialOnRing

variable {F Γ B V : Type*} [CommRing F] [Monoid Γ] [CommRing B] [Algebra F B]
  [MulSemiringAction Γ B] [SMulCommClass Γ F B] [AddCommGroup V] [Module F V]

/-- If `g : Γ` acts trivially on `B`, then `ρ.periodAction B g` coincides with the `B`-linear
base change `(ρ g).baseChange B`. -/
theorem periodAction_eq_baseChange_of_smul_eq (ρ : Representation F Γ V) {g : Γ}
    (hg : ∀ b : B, g • b = b) (x : B ⊗[F] V) :
    ρ.periodAction B g x = (ρ g).baseChange B x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [periodAction_tmul, hg]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `g : Γ` acts trivially on `B` and fixes a `B`-spanning subset `S` of `B ⊗[F] V`, and `B`
is faithful over `F` with `V` flat over `F`, then `ρ g = 1`. -/
theorem eq_one_of_periodAction_eq_on_spanning [FaithfulSMul F B] [Module.Flat F V]
    (ρ : Representation F Γ V) {g : Γ} (hg : ∀ b : B, g • b = b) {S : Set (B ⊗[F] V)}
    (hspan : Submodule.span B S = ⊤) (hfix : ∀ x ∈ S, ρ.periodAction B g x = x) :
    ρ g = 1 := by
  have hbase : (ρ g).baseChange B = LinearMap.id := by
    refine LinearMap.ext_on hspan fun x hx ↦ ?_
    rw [← periodAction_eq_baseChange_of_smul_eq ρ hg, hfix x hx, LinearMap.id_apply]
  ext v
  refine Module.Flat.tensorProduct_mk_injective F V B ?_
  simpa using LinearMap.congr_fun hbase ((1 : B) ⊗ₜ[F] v)

end TrivialOnRing

section FactorFilter

variable {F Γ G V : Type*} [Field F] [Group Γ] [Group G] [AddCommGroup V] [Module F V]
  (B E : Type*) [CommRing B] [Algebra F B] [Nontrivial B] [MulSemiringAction Γ B]
  [SMulCommClass Γ F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass Γ E B]

/-- If `j.ker` acts trivially on a nontrivial period ring `B`, `𝓟 (j.ker : Set Γ) ≤ l`, and `ρ`
is admissible along `l`, then `j.ker ≤ ρ.ker`. -/
theorem ker_le_ker_of_periodComparisonFilter_surjective (ρ : Representation F Γ V) (j : Γ →* G)
    (hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b) {l : Filter Γ} (hl : 𝓟 (j.ker : Set Γ) ≤ l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    j.ker ≤ ρ.ker := fun g hg ↦ by
  refine eq_one_of_periodAction_eq_on_spanning ρ (hB g hg)
    ((periodComparisonFilter_surjective_iff_span_eq_top ρ l).mp hsurj) fun x hx ↦ ?_
  exact (mem_periodInvariantsFilter_iff ρ l).mp hx |>.filter_mono hl hg

/-- If `j : Γ →* G` is surjective, `j.ker` acts trivially on a nontrivial period ring `B`,
`𝓟 (j.ker : Set Γ) ≤ l`, and `ρ` is admissible along `l`, then `ρ` factors uniquely through `j`. -/
theorem existsUnique_comp_eq_of_periodComparisonFilter_surjective (ρ : Representation F Γ V)
    (j : Γ →* G) (hj_surj : Function.Surjective j) (hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b)
    {l : Filter Γ} (hl : 𝓟 (j.ker : Set Γ) ≤ l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃! ρ' : Representation F G V, ρ'.comp j = ρ := by
  have hker : j.ker ≤ ρ.ker :=
    ker_le_ker_of_periodComparisonFilter_surjective B E ρ j hB hl hsurj
  let e : Γ ⧸ j.ker ≃* G := QuotientGroup.quotientKerEquivOfSurjective j hj_surj
  have hq : ∀ γ : Γ, e.symm (j γ) = (γ : Γ ⧸ j.ker) := fun γ ↦
    e.injective (by rw [e.apply_symm_apply]; rfl)
  refine ⟨(QuotientGroup.lift j.ker ρ hker).comp e.symm.toMonoidHom, ?_, fun ρ' hρ' ↦ ?_⟩
  · ext γ v
    simp [hq]
  · ext g v
    obtain ⟨γ, rfl⟩ := hj_surj g
    simpa [hq] using LinearMap.congr_fun (DFunLike.congr_fun hρ' γ) v

/-- Under a surjective `j : Γ →* G` compatible with the action on a nontrivial period ring `B`,
a representation `ρ` admissible along `l ≥ 𝓟 (j.ker)` factors as `ρ'.comp j` with `ρ'`
admissible along `l.map j`. -/
theorem exists_comp_eq_and_periodComparisonFilter_surjective [MulSemiringAction G B]
    [SMulCommClass G F B] [SMulCommClass G E B] (ρ : Representation F Γ V) (j : Γ →* G)
    (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    {l : Filter Γ} (hl : 𝓟 (j.ker : Set Γ) ≤ l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparisonFilter B E (l.map j)) := by
  have hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b := fun g hg b ↦ by
    rw [hj_smul, hg, one_smul]
  obtain ⟨ρ', hρ', -⟩ :=
    existsUnique_comp_eq_of_periodComparisonFilter_surjective B E ρ j hj_surj hB hl hsurj
  refine ⟨ρ', hρ', (periodComparisonFilter_surjective_comp_iff ρ' j hj_smul l).mp ?_⟩
  rwa [hρ']

/-- Global (`periodComparison`) specialization of `ker_le_ker_of_periodComparisonFilter_surjective`:
if `j.ker` acts trivially on `B` and `ρ.periodComparison B E` is surjective, then
`j.ker ≤ ρ.ker`. -/
theorem ker_le_ker_of_periodComparison_surjective (ρ : Representation F Γ V) (j : Γ →* G)
    (hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b) (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    j.ker ≤ ρ.ker :=
  ker_le_ker_of_periodComparisonFilter_surjective B E ρ j hB le_top
    ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)

/-- Global (`periodComparison`) specialization of
`existsUnique_comp_eq_of_periodComparisonFilter_surjective`. -/
theorem existsUnique_comp_eq_of_periodComparison_surjective (ρ : Representation F Γ V) (j : Γ →* G)
    (hj_surj : Function.Surjective j) (hB : ∀ g ∈ j.ker, ∀ b : B, g • b = b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃! ρ' : Representation F G V, ρ'.comp j = ρ :=
  existsUnique_comp_eq_of_periodComparisonFilter_surjective B E ρ j hj_surj hB le_top
    ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)

/-- Global (`periodComparison`) specialization of
`exists_comp_eq_and_periodComparisonFilter_surjective`: `ρ` factors as `ρ'.comp j` with
`ρ'.periodComparison B E` surjective. -/
theorem exists_comp_eq_and_periodComparison_surjective [MulSemiringAction G B]
    [SMulCommClass G F B] [SMulCommClass G E B] (ρ : Representation F Γ V) (j : Γ →* G)
    (hj_surj : Function.Surjective j) (hj_smul : ∀ (γ : Γ) (b : B), γ • b = j γ • b)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃ ρ' : Representation F G V,
      ρ'.comp j = ρ ∧ Function.Surjective (ρ'.periodComparison B E) := by
  obtain ⟨ρ', hρ', hsurj'⟩ := exists_comp_eq_and_periodComparisonFilter_surjective B E ρ j hj_surj
    hj_smul le_top ((periodComparisonFilter_surjective_top_iff ρ).mpr hsurj)
  rw [Filter.map_top, hj_surj.range_eq, Filter.principal_univ,
    periodComparisonFilter_surjective_top_iff] at hsurj'
  exact ⟨ρ', hρ', hsurj'⟩

end FactorFilter

end Representation
