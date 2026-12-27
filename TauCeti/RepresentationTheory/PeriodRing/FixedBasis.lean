/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.RepresentationTheory.PeriodRing.Filter.Basis

/-!
# Bases of invariant vectors over period fields and regular period rings

Let `B` be a regular period ring for a monoid `G` (`TauCeti.IsRegularPeriodRing`), `W` a
torsion-free `B`-module, and `σ g : W → W` (`g : G`) maps semilinear over the action of `g` on
`B`. If the `G`-invariant vectors span `W`, then `W` has a `B`-basis of `G`-invariant vectors. The
first condition of regularity says that a `G`-invariant fraction `b / c` lies in the image of the
field `E`, so in particular `c ∣ b`; this is the hypothesis of
`TauCeti.exists_basis_forall_eventually_apply_eq` for the filter `⊤`.

## Main results

* `Representation.periodComparison_surjective_iff_exists_basis_of_isField` shows that when
  `B` is a field the comparison map is surjective exactly when `B ⊗[F] V` admits a `B`-basis
  of `G`-invariant periods. The coefficient semiring `F` can be arbitrary and `E` need not
  be the whole fixed field of `B`.
* `TauCeti.IsRegularPeriodRing.exists_basis_forall_apply_eq`: a basis of invariant vectors.
* `Representation.exists_basis_mem_periodInvariants`,
  `Representation.periodComparison_surjective_iff_exists_basis`: for a regular period ring `B`,
  global `B`-admissibility is equivalent to `B ⊗[F] V` admitting a `B`-basis of `G`-invariant
  periods.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §5.2.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* The formal proof whose route this follows: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  `Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.fontaine_regularity`,
  `New.Period.le_of_fixed_mem_of_saturated`, `New.Period.IsAdmissible.exists_basis`).
-/

public section

open Module

namespace TauCeti.IsRegularPeriodRing

variable {F E G B W : Type*} [Field F] [Field E] [CommRing B] [Algebra F B] [Algebra E B]
  [Monoid G] [MulSemiringAction G B] [AddCommGroup W] [Module B W] [IsTorsionFree B W]

/-- **A basis of invariant vectors over a regular period ring.** If `B` is a regular period ring
for `G`, the maps `σ g : W → W` of a torsion-free `B`-module are semilinear over the action of
`g` on `B`, and the vectors fixed by every `σ g` span `W`, then `W` has a `B`-basis of vectors
fixed by every `σ g`. -/
theorem exists_basis_forall_apply_eq (h : IsRegularPeriodRing F E G B)
    (σ : (g : G) → W →ₛₗ[MulSemiringAction.toRingHom G B g] W)
    (hspan : Submodule.span B {x : W | ∀ g, σ g x = x} = ⊤) :
    ∃ (s : Set W) (b : Basis s B W), ∀ i g, σ g (b i) = b i := by
  have := h.isDomain
  simp_rw [← Filter.eventually_top (α := G)] at hspan ⊢
  refine TauCeti.exists_basis_forall_eventually_apply_eq (fun b c hc hbc ↦ ?_) hspan
  simp only [Filter.eventually_top, MulSemiringAction.toRingHom_apply] at hbc
  obtain ⟨e, he⟩ := h.exists_algebraMap_mul_eq hc hbc
  exact ⟨algebraMap E B e, by rw [← he, mul_comm]⟩

end TauCeti.IsRegularPeriodRing

open scoped TensorProduct

namespace Representation

/-- If `B` is a field, the comparison map `ρ.periodComparison B E` is surjective precisely when
`B ⊗[F] V` has a `B`-basis whose vectors belong to `ρ.periodInvariants B E`. Both `F` and `E` may
be commutative semirings. The image of `E` need not be the full fixed field of `B`. -/
theorem periodComparison_surjective_iff_exists_basis_of_isField
    {F G B E V : Type*} [CommSemiring F] [CommRing B] [Algebra F B] [AddCommMonoid V] [Module F V]
    [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V) (h : IsField B) :
    Function.Surjective (ρ.periodComparison B E) ↔
      ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)), ∀ i, b i ∈ ρ.periodInvariants B E := by
  let := h.toField
  rw [ρ.periodComparison_surjective_iff_span_eq_top B E, eq_top_iff]
  exact ⟨fun hs ↦ ⟨_, Basis.ofSpan hs, fun i ↦ Basis.ofSpan_subset hs ⟨i, rfl⟩⟩,
    fun ⟨_, b, hb⟩ ↦ b.span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.mpr hb))⟩

variable {F G B E V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [Field E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)

/-- For a regular period ring `B`, if `periodComparison B E` is surjective then `B ⊗[F] V` has a
`B`-basis of elements of `periodInvariants B E`. -/
theorem exists_basis_mem_periodInvariants (h : TauCeti.IsRegularPeriodRing F E G B)
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)), ∀ i, b i ∈ ρ.periodInvariants B E := by
  have := h.isDomain
  have hset : (ρ.periodInvariants B E : Set (B ⊗[F] V)) =
      {x | ∀ g : G, ρ.periodAction B g x = x} :=
    Set.ext fun _ ↦ mem_periodInvariants_iff ρ
  obtain ⟨s, b, hb⟩ := h.exists_basis_forall_apply_eq (ρ.periodAction B)
    (hset ▸ (ρ.periodComparison_surjective_iff_span_eq_top B E).mp hsurj)
  exact ⟨s, b, fun i ↦ (mem_periodInvariants_iff ρ).mpr (hb i)⟩

/-- For a regular period ring `B`, `periodComparison B E` is surjective if and only if `B ⊗[F] V`
admits a `B`-basis of elements of `periodInvariants B E`. -/
theorem periodComparison_surjective_iff_exists_basis (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Surjective (ρ.periodComparison B E) ↔
      ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)), ∀ i, b i ∈ ρ.periodInvariants B E :=
  ⟨ρ.exists_basis_mem_periodInvariants h, fun ⟨_, b, hb⟩ ↦
    (ρ.periodComparisonFilter_surjective_top_iff (B := B) (E := E)).mp <|
      ρ.periodComparisonFilter_surjective_of_basis ⊤ b fun i ↦
        (ρ.periodInvariantsFilter_top (B := B) (E := E)).symm ▸ hb i⟩

end Representation
