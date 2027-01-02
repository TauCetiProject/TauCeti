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
import TauCeti.CategoryTheory.Abelian.Projective.Cover.Basic
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Common upper composition factors for adapted orders

For an adapted order, any maximal label occurring in a module with essential simple
socle dominates its socle label. Thus an arbitrary simple subquotient and the socle
have a common upper bound occurring in the module. For incomparable labels both
inequalities are strict.

If the covering projective at `i` maps nontrivially to a module, a standard at
some label `k ≥ i` does too. In particular, a nonzero module supported on a set of
labels receives a nonzero map from a standard indexed by that set.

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

/-- When there is no label strictly above `i` in a module, the image of every map from
the covering projective at `i` is supported on the lower set of `i` for an adapted order. -/
theorem IsAdapted.supportedOn_of_maximal (h : IsAdapted D) (f : D.P i ⟶ M)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k) :
    D.supportedOn {k | k ≤ i} (ModuleCat.of R (LinearMap.range f.hom)) := by
  refine (D.supportedOn _).prop_of_iso (ModuleCat.imageIsoRange f) ?_
  refine (D.supportedOn_iff _ _).2 fun j hji g ↦ ?_
  by_contra hg
  obtain ⟨l, hjl, hl, -⟩ := D.exists_maximal_ne_zero_to_image (j := j) f ⟨g, hg⟩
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

/-- For an adapted preorder, a nonzero map from the covering projective at `i`
to `M` yields a nonzero map to `M` from a standard at some label `k ≥ i`. -/
theorem IsAdapted.exists_le_standardQuotient_hom_ne_zero (h : IsAdapted D)
    (f : D.P i ⟶ M) (hf : f ≠ 0) :
    ∃ k, i ≤ k ∧ ∃ g : standardQuotient D.P k ⟶ M, g ≠ 0 := by
  have : Finite I := D.finite
  obtain ⟨k, hik, hk⟩ :=
    Finite.exists_le_maximal (p := fun l ↦ ∃ g : D.P l ⟶ M, g ≠ 0) (a := i) ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hk.prop
  obtain ⟨u, hu, -⟩ := (existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range D k g).mpr
    (h.supportedOn_of_maximal g fun _ ↦ hk.not_gt)
  exact ⟨k, hik, u, fun e ↦ hg (by rw [← hu, e, comp_zero])⟩

/-- A nonzero module supported on a set receives a nonzero map from a standard
at a label in that set. -/
theorem IsAdapted.exists_standardQuotient_hom_ne_zero (h : IsAdapted D)
    {s : Set I} {X : ModuleCat.{v} R}
    (hX : D.supportedOn s X) (hne : ¬ IsZero X) :
    ∃ i ∈ s, ∃ f : standardQuotient D.P i ⟶ X, f ≠ 0 := by
  rw [← D.supportedOn_empty, D.supportedOn_iff] at hne
  simp only [not_forall] at hne
  obtain ⟨i, -, f, hf⟩ := hne
  obtain ⟨k, -, g, hg⟩ := h.exists_le_standardQuotient_hom_ne_zero f hf
  exact ⟨k, D.mem_of_supportedOn_of_ne_zero hX (standardQuotientπ D.P k ≫ g)
    (fun e ↦ hg (zero_of_epi_comp _ e)), g, hg⟩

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

/-- For an adapted preorder, suppose no label in the projective support of `M` is strictly
above `i`. A map from `M` to an essential extension of the simple at `i` then vanishes after
composition with any map to an essential extension of the simple at `j` whenever `¬ j ≤ i`. -/
theorem IsAdapted.comp_eq_zero_of_maximal (h : IsAdapted D)
    {X Y : ModuleCat.{v} R} {u : D.L i ⟶ X} (hu : IsEssentialMono u)
    (hmax : ∀ k, (∃ g : D.P k ⟶ M, g ≠ 0) → ¬ i < k)
    (g : M ⟶ X) (hj : ¬ j ≤ i) {t : D.L j ⟶ Y} (ht : IsEssentialMono t)
    (f : X ⟶ Y) : g ≫ f = 0 := by
  by_contra hf
  have hn : g ≠ 0 := fun e ↦ hf (by rw [e, zero_comp])
  obtain ⟨s, -, hs⟩ := hu.exists_comp_eq_of_mono _ (image_ne_zero_of_ne_zero hn)
  have ne : image.ι g ≫ f ≠ 0 := fun e ↦ hf (by
    rw [← image.fac g, Category.assoc, e, comp_zero])
  obtain ⟨a, ha'⟩ := ht.exists_ne_zero_of_epi (D.projection j) ne
  obtain ⟨l, hjl, hl, c, hc⟩ :=
    D.exists_maximal_ne_zero_to_image (j := j) g ⟨a, ha'⟩
  have hil := h.le_of_maximal s hs hl.prop fun _ ↦ hl.not_gt
  exact hmax l ⟨c, fun e ↦ hc (by rw [e, zero_comp])⟩
    (lt_of_le_not_ge hil fun hli ↦ hj (hjl.trans hli))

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
