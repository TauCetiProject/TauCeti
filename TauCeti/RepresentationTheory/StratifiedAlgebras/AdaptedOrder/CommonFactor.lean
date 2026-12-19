/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic
import Mathlib.Algebra.Category.ModuleCat.Images
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Category.ModuleCat.EssentialQuotient
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Common upper composition factors for adapted orders

For an adapted order, any maximal label occurring in a module with essential simple
socle dominates its socle label. Thus an arbitrary simple subquotient and the socle
have a common upper bound occurring in the module. For incomparable labels both
inequalities are strict.

## References

* T. Conde,
  [On certain strongly quasihereditary algebras](https://teresaconde.xyz/files/thesis.pdf),
  Definition 1.4.2.
* A. Rodriguez Rasmussen,
  [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Definition 2.2 and Lemma 2.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {M : ModuleCat.{v} R} {i j : I}

variable [Preorder I]

/-- A label in the image of `f` lies below a maximal label there. A map from the
corresponding projective lifts to the source with nonzero composite through `f`. -/
theorem exists_maximal_ne_zero_to_image {N : ModuleCat.{v} R} (f : M ⟶ N)
    (hj : ∃ g : D.P j ⟶ image f, g ≠ 0) :
    ∃ l, j ≤ l ∧ Maximal (fun k ↦ ∃ g : D.P k ⟶ image f, g ≠ 0) l ∧
      ∃ t : D.P l ⟶ M, t ≫ f ≠ 0 := by
  have : Finite I := D.finite
  obtain ⟨l, hjl, hl⟩ := Finite.exists_le_maximal
    (p := fun k ↦ ∃ b : D.P k ⟶ image f, b ≠ 0) (a := j) hj
  obtain ⟨b, hb⟩ := hl.prop
  obtain ⟨t, ht⟩ := Projective.factors b (factorThruImage f)
  refine ⟨l, hjl, hl, t, ?_⟩
  intro e
  apply hb
  apply zero_of_comp_mono (image.ι f)
  rw [← ht, Category.assoc, image.fac, e]

/-- When there is no label strictly above `i` in a module, the image of every map from
the covering projective at `i` is supported on the lower set of `i` for an adapted order. -/
theorem IsAdapted.supportedOn_of_maximal (h : IsAdapted D) (f : D.P i ⟶ M)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k) :
    D.supportedOn {k | k ≤ i} (ModuleCat.of R (LinearMap.range f.hom)) := by
  refine (D.supportedOn _).prop_of_iso (ModuleCat.imageIsoRange f) ?_
  refine (D.supportedOn_iff _ _).2 fun j hji g ↦ ?_
  by_contra hg
  obtain ⟨l, hjl, hl, -⟩ := exists_maximal_ne_zero_to_image (D := D) (j := j) f ⟨g, hg⟩
  have himax (k : I) (hk : ∃ g : D.P k ⟶ image f, g ≠ 0) : ¬ i < k := by
    obtain ⟨g, hg⟩ := hk
    exact hmax k ⟨g ≫ image.ι f, fun e ↦ hg (zero_of_comp_mono _ e)⟩
  have hli : ¬ l ≤ i := fun e ↦ hji (hjl.trans e)
  have hil : ¬ i ≤ l := fun e ↦ himax l hl.prop (lt_of_le_not_ge e hli)
  -- Realize the maximal label l as the simple socle of a quotient with simple head i.
  obtain ⟨U, a, b, ha, hb⟩ :=
    ((D.cover l).isEssentialEpi.exists_mono_epi_iff_exists_ne_zero (image f)).2 hl.prop
  obtain ⟨Y, q, t, hq, ht, -⟩ := ModuleCat.exists_epi_isEssentialMono_of_mono_epi a b
  have := ht.mono
  have hne : factorThruImage f ≫ q ≠ 0 := fun e ↦ Simple.not_isZero (D.L l)
    (IsZero.of_mono t (IsZero.of_epi_eq_zero _ e))
  obtain ⟨p, -, hp⟩ := (D.cover i).isEssentialEpi.exists_comp_eq_of_epi (factorThruImage f ≫ q) hne
  obtain ⟨k, ⟨b', hb'⟩, hk⟩ :=
    (isAdapted_def D).mp h i l hil hli Y p t hp ht
  obtain ⟨g', hg'⟩ := Projective.factors b' q
  have hk' : ∃ u : D.P k ⟶ image f, u ≠ 0 :=
    ⟨g', fun e ↦ hb' (hg'.symm.trans (by rw [e, zero_comp]))⟩
  exact hk.elim (himax k hk') (hl.not_gt hk')

/-- Adaptedness is equivalent to the lower support test on images of covering projectives
at maximal labels. -/
theorem isAdapted_iff_supportedOn_of_maximal :
    IsAdapted D ↔ ∀ (i : I) (M : ModuleCat.{v} R) (f : D.P i ⟶ M),
      (∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k) →
      D.supportedOn {k | k ≤ i} (ModuleCat.of R (LinearMap.range f.hom)) := by
  refine ⟨fun h _ _ ↦ h.supportedOn_of_maximal, ?_⟩
  rw [isAdapted_def]
  intro h i j _ hji M p s hp hs
  have := hp.epi
  obtain ⟨f, hf⟩ := D.exists_ne_zero_of_epi p
  by_contra he
  exact hji (D.mem_of_supportedOn_range hs hf
    (h i M f fun k hk hik ↦ he ⟨k, hk, .inl hik⟩))

/-- For any adapted order, each maximal label in the support of a module
with essential simple socle dominates its socle label. -/
theorem IsAdapted.le_of_maximal (h : IsAdapted D) (s : D.L j ⟶ M)
    (hs : IsEssentialMono s) (hi : ∃ f : D.P i ⟶ M, f ≠ 0)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k) : j ≤ i := by
  obtain ⟨f, hf⟩ := hi
  exact D.mem_of_supportedOn_range hs hf (h.supportedOn_of_maximal f hmax)

/-- An incomparable simple subquotient and essential simple socle have a common strictly
higher simple subquotient for every adapted order. -/
theorem IsAdapted.exists_common_factor (h : IsAdapted D) (hij : ¬ i ≤ j) (hji : ¬ j ≤ i)
    (s : D.L j ⟶ M) (hs : IsEssentialMono s) (hi : ∃ f : D.P i ⟶ M, f ≠ 0) :
    ∃ k, (∃ f : D.P k ⟶ M, f ≠ 0) ∧ i < k ∧ j < k := by
  have : Finite I := D.finite
  obtain ⟨k, hik, hk⟩ :=
    Finite.exists_le_maximal (p := fun l ↦ ∃ f : D.P l ⟶ M, f ≠ 0) hi
  have hjk := h.le_of_maximal s hs hk.prop fun _ ↦ hk.not_gt
  exact ⟨k, hk.prop, lt_of_le_not_ge hik (fun e ↦ hji (hjk.trans e)),
    lt_of_le_not_ge hjk (fun e ↦ hij (hik.trans e))⟩

/-- The definitions requiring a factor strictly above either label and strictly
above both labels agree for the essential head and socle test. -/
theorem isAdapted_iff_exists_common_factor :
    IsAdapted D ↔ ∀ i j, ¬ i ≤ j → ¬ j ≤ i →
      ∀ (M : ModuleCat.{v} R) (p : M ⟶ D.L i) (s : D.L j ⟶ M),
        IsEssentialEpi p → IsEssentialMono s →
          ∃ k, (∃ f : D.P k ⟶ M, f ≠ 0) ∧ i < k ∧ j < k := by
  constructor
  · intro h i j hij hji M p s hp hs
    apply h.exists_common_factor hij hji s hs
    have := hp.epi
    exact D.exists_ne_zero_of_epi p
  · rw [isAdapted_def]
    intro h i j hij hji M p s hp hs
    obtain ⟨k, hk, hik, -⟩ := h i j hij hji M p s hp hs
    exact ⟨k, hk, .inl hik⟩

/-- In finite length, the common strictly higher factor can be expressed by
a nonzero Jordan–Hölder multiplicity. -/
theorem IsAdapted.exists_common_factor_of_jordanHolderMultiplicity_ne_zero
    [IsNoetherian R M] [IsArtinian R M] (h : IsAdapted D)
    (hij : ¬ i ≤ j) (hji : ¬ j ≤ i) (s : D.L j ⟶ M) (hs : IsEssentialMono s)
    (hi : jordanHolderMultiplicity R M (D.L i) ≠ 0) :
    ∃ k, jordanHolderMultiplicity R M (D.L k) ≠ 0 ∧ i < k ∧ j < k := by
  have hiff (k : I) :
      jordanHolderMultiplicity R M (D.L k) ≠ 0 ↔ ∃ f : D.P k ⟶ M, f ≠ 0 := by
    rw [(D.cover k).jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
    exact ModuleCat.homAddEquiv.symm.toEquiv.exists_congr fun _ ↦
      ModuleCat.homAddEquiv.symm.map_ne_zero_iff.symm
  obtain ⟨k, hk, hk'⟩ := h.exists_common_factor hij hji s hs ((hiff i).mp hi)
  exact ⟨k, (hiff k).mpr hk, hk'⟩

end TauCeti.StratifiedAlgebras
