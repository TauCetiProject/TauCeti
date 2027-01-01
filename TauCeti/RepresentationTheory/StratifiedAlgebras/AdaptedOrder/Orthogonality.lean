/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Criterion
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Ext
import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Standard.Hom

/-!
# First extensions and support for an adapted preorder

Standards have no first extensions to proper costandards. When the source label
is strictly smaller, use relative injectivity. Otherwise the pseudostandard
at the source is projective relative to the target, and adaptedness identifies
the pseudostandard with the standard.

First extensions from a quotient of a standard to a proper costandard outside
the support of the kernel also vanish. Suppose the allowed standards in a flag
are supported on the chosen set of labels. Maps to the excluded proper
costandards then detect support on any module with a flag by quotients of
these standards, even when the standards have infinite length.

At a singleton target stratum, assume the marks outside the strict lower set
of the target give injective envelopes. For an adapted preorder, a module with
a standard flag for any exact structure admits a nonzero map to the costandard
exactly when it admits one to the corresponding proper costandard.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, *Standardly Stratified
  Algebras and Tilting*, [preprint](https://agostoni.web.elte.hu/papers/tilting.pdf),
  Lemma 1.2, for orthogonality in the totally ordered case.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, Lemma 4(v) and §4.1, Theorem 2, for Hom and
  Ext orthogonality for stratified algebras with a preorder.
* T. Conde, [On certain strongly quasihereditary algebras](https://doi.org/10.5287/ora-qxgmokq2b),
  Definition 1.4.2, for adapted orders.
* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Definition 2.5 and Lemma 2.10, for the pseudostandard comparison used here
  to obtain degree-one vanishing under adaptedness alone.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}

namespace IsAdapted

variable [Preorder I] {E : I → ModuleCat.{v} R} {ι : ∀ k, D.L k ⟶ E k}

section

variable [HasExt.{t} (ModuleCat.{v} R)] {i j : I}

/-- For an adapted preorder, standards and proper costandards are orthogonal
in degree one. Only the labels outside the strict lower set of the target
need injective envelopes. -/
theorem ext_standardQuotient_properCostandard_eq_zero (h : IsAdapted D)
    (hι : ∀ k, ¬ k < j → IsEssentialMono (ι k)) (hE : ∀ k, ¬ k < j → Injective (E k))
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  by_cases hij : i < j
  · have := hE j (lt_irrefl j)
    exact ext_standardQuotient_properCostandard_eq_zero_of_lt hι hij x
  have := h.isIso_pseudostandardComparison i
  refine ext_eq_zero_of_iso (asIso (pseudostandardComparison D.P i)).symm ?_ x
  -- No label in the target support is strictly above the source.
  refine @ext_standardQuotient_eq_zero_of_supportedOn R _ I (LE.ofLT I) i _ _ D ?_
  refine (D.supportedOn_le_supportedOn_iff _ _).mpr ?_ _ (supportedOn_properCostandard_of_mono j
    (fun k hk ↦ ⟨ι k, (hι k (fun h ↦ hk h.le)).mono⟩) (fun k hk ↦ hE k (fun h ↦ hk h.le)))
  exact fun k hk ↦ LE.ofLT_le_iff.mpr fun hik ↦ hij (lt_of_lt_of_le hik hk)

/-- Quotients of a standard have no first extensions to proper costandards
outside the support of the kernel of the quotient map. -/
theorem ext_properCostandard_eq_zero_of_epi_standardQuotient
    (h : IsAdapted D) {s : Set I}
    (hι : ∀ k, ¬ k < i → IsEssentialMono (ι k)) (hE : ∀ k, ¬ k < i → Injective (E k))
    (hi : i ∉ s) {M : ModuleCat.{v} R} (q : standardQuotient D.P j ⟶ M) [Epi q]
    (hK : D.supportedOn s (kernel q))
    (x : Ext.{t} M (properCostandard ι i) 1) : x = 0 := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (kernelSequence_shortExact q) _ x
    (h.ext_standardQuotient_properCostandard_eq_zero hι hE _) (add_zero 1)
  have hy0 := D.hom_eq_zero_of_supportedOn
    (isEssentialMono_properCostandardSocle ι i (hι i (lt_irrefl i))) hK hi (Ext.addEquiv₀ y)
  have hy' : y = 0 := Ext.addEquiv₀.map_eq_zero_iff.mp hy0
  rw [hy', Ext.comp_zero] at hy
  exact hy.symm

end

/-- For any exact structure, maps to the excluded proper costandards detect
support on a module with a flag by quotients of standards. Only standards
whose labels are allowed need to satisfy the support bound. -/
theorem supportedOn_of_hom_properCostandard_eq_zero_of_hasFiniteFlag
    (h : IsAdapted D) {s r : Set I}
    (hι : ∀ i, i ∉ s → ∀ k, ¬ k < i → IsEssentialMono (ι k))
    (hE : ∀ i, i ∉ s → ∀ k, ¬ k < i → Injective (E k))
    (hΔ : ∀ k ∈ r, k ∈ s → D.supportedOn s (standardQuotient D.P k))
    {B : ExactStructure (ModuleCat.{v} R)} {M : ModuleCat.{v} R}
    (hM : B.hasFiniteFlag (fun Y ↦ ∃ k ∈ r, ∃ q : standardQuotient D.P k ⟶ Y, Epi q) M)
    (hh : ∀ i, i ∉ s → ∀ f : M ⟶ properCostandard ι i, f = 0) : D.supportedOn s M := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun Y ↦
    (∀ i, i ∉ s → ∀ f : Y ⟶ properCostandard ι i, f = 0) → D.supportedOn s Y)
    (fun hZ _ ↦ (D.supportedOn s).prop_of_isZero hZ) ?_ hh
  rintro S hS ih ⟨k, hk, q, hq⟩ h₂
  have hs := B.shortExact_of_conflation hS
  by_cases hn : q = 0
  · have := hs.isIso_f_iff.mpr (IsZero.of_epi_eq_zero q hn)
    exact (D.supportedOn s).prop_of_iso (asIso S.f)
      (ih fun i hi f ↦ zero_of_epi_comp (inv S.f) (h₂ i hi _))
  -- A nonzero quotient retains the simple head, so its label is allowed.
  obtain ⟨p, -, he⟩ := (isEssentialEpi_standardHead D k le_rfl).exists_comp_eq_of_epi q hn
  have := he.epi
  have := hs.epi_g
  have hks : k ∈ s := by
    by_contra hks
    have := (isEssentialMono_properCostandardSocle ι k (hι k hks k (lt_irrefl k))).mono
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero (properCostandardSocle ι k)
      (zero_of_epi_comp (S.g ≫ p) (h₂ k hks _)))
  refine (D.supportedOn s).prop_X₂_of_shortExact hs (ih ?_)
    ((D.supportedOn s).prop_of_epi q (hΔ k hk hks))
  intro i hi f
  obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
    (h.ext_properCostandard_eq_zero_of_epi_standardQuotient (hι i hi) (hE i hi) hi q
      ((D.supportedOn s).prop_of_mono (kernel.ι q) (hΔ k hk hks))) f
  rw [← hg, h₂ i hi g, comp_zero]

/-- Detect support on a quotient of a standard-filtered module by testing maps
to excluded proper costandards. Only the allowed standards in the flag need
the support bound. -/
theorem supportedOn_of_hom_properCostandard_eq_zero (h : IsAdapted D) {s r : Set I}
    (hι : ∀ i, i ∉ s → ∀ k, ¬ k < i → IsEssentialMono (ι k))
    (hE : ∀ i, i ∉ s → ∀ k, ¬ k < i → Injective (E k))
    (hΔ : ∀ k ∈ r, k ∈ s → D.supportedOn s (standardQuotient D.P k))
    {X M : ModuleCat.{v} R}
    (hX : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P r) X)
    (π : X ⟶ M) [Epi π]
    (hh : ∀ i, i ∉ s → ∀ f : M ⟶ properCostandard ι i, f = 0) : D.supportedOn s M := by
  -- The image flag has quotients of the original standards as factors.
  let Q : ObjectProperty (ModuleCat.{v} R) :=
    fun Y ↦ ∃ k ∈ r, ∃ q : standardQuotient D.P k ⟶ Y, Epi q
  have hM : (ExactStructure.abelian _).hasFiniteFlag Q M := by
    refine ExactStructure.hasFiniteFlag_of_epi ?_ π
      ((ExactStructure.abelian _).hasFiniteFlag_monotone ?_ _ hX)
    · rintro A B f _ ⟨k, hk, q, hq⟩
      exact (ExactStructure.abelian _).le_hasFiniteFlag Q _ ⟨k, hk, q ≫ f, inferInstance⟩
    · intro A hA
      obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff D.P).mp hA
      exact ⟨k, hk, e.inv, inferInstance⟩
  exact h.supportedOn_of_hom_properCostandard_eq_zero_of_hasFiniteFlag
    hι hE hΔ hM hh

/-- At a singleton stratum, a module with a standard flag for any exact structure
admits a nonzero map to the costandard exactly when it admits one to the proper
costandard. Other strata may have several labels. -/
theorem exists_hom_properCostandard_ne_zero_iff (h : IsAdapted D) (j : I)
    (hι : ∀ k, ¬ k < j → IsEssentialMono (ι k)) (hE : ∀ k, ¬ k < j → Injective (E k))
    (hsingle : ∀ k, k ≤ j → j ≤ k → k = j)
    {B : ExactStructure (ModuleCat.{v} R)} {s : Set I} {M : ModuleCat.{v} R}
    (hM : B.hasFiniteFlag (standardObjects D.P s) M) :
    (∃ f : M ⟶ properCostandard ι j, f ≠ 0) ↔ ∃ f : M ⟶ costandard E j, f ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hj : D.supportedOn {k | k ≤ j} (D.L j) := (D.supportedOn_simple_iff _ _).mpr le_rfl
    let m := properCostandardToCostandard (ι := ι) (i := j) fun k hk f ↦
      D.hom_eq_zero_of_supportedOn (hι k (fun h ↦ hk h.le)) hj hk (ι j ≫ f)
    exact ⟨f ≫ m, fun hz ↦ hf (zero_of_comp_mono m hz)⟩
  contrapose!
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun X ↦
    (∀ f : X ⟶ properCostandard ι j, f = 0) → ∀ g : X ⟶ costandard E j, g = 0)
    (fun hX _ g ↦ hX.eq_of_src g 0) ?_
  intro S hS ih h₃ hz g
  obtain ⟨k, _, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := B.shortExact_of_conflation hS
  -- The last factor cannot have label j, by the map through its simple head.
  have hkj : k ≠ j := by
    rintro rfl
    have := hs.epi_g
    have := (hι k (lt_irrefl k)).mono
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero (properCostandardSocle ι k)
      (zero_of_epi_comp (S.g ≫ e.hom ≫ standardHead D k le_rfl) (hz _)))
  -- Maps to the proper costandard extend from the preceding stage.
  have hf : S.f ≫ g = 0 := by
    refine ih ?_ _
    intro f
    obtain ⟨u, hu⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
      (ext_eq_zero_of_iso e (h.ext_standardQuotient_properCostandard_eq_zero hι hE)) f
    rw [← hu, hz u, comp_zero]
  have pair := B.isKernelCokernelPair S hS
  have hd : pair.desc g hf = 0 := zero_of_epi_comp e.inv
    (hom_standardQuotient_costandard_eq_zero (i := k) (j := j) (E := E) D
      (fun _ ↦ ⟨ι j, hι j (lt_irrefl j)⟩) (fun hk ↦ ⟨ι k, (hι k (fun h ↦ hk h.le)).mono⟩)
      (fun hk ↦ hE k (fun h ↦ hk h.le)) (fun h ↦ hkj (hsingle k h.1 h.2)) _)
  rw [← pair.g_desc g hf, hd, comp_zero]

end IsAdapted

end TauCeti.StratifiedAlgebras
