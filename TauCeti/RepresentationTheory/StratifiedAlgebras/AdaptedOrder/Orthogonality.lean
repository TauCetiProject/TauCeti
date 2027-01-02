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

Fix an adapted preorder. For a target `j`, assume that every simple at a label
`k` with `¬ k < j` embeds essentially in `E k`. Assume injectivity of `E j` and
of `E k` whenever `¬ k ≤ j`. Then standards have no first extensions to the
proper costandard at `j`, for arbitrary marks. The same vanishing holds for
a quotient of a standard if `j` lies outside the support of the kernel.

For an adapted preorder, support detection can fail for arbitrary marks.
Let `r` be the allowed flag labels and `s` the proposed support. At every tested
label `i ∈ r \ s`, the mark `ι i` must be monic and the essential embedding and
injectivity hypotheses for first-extension vanishing must hold with target `i`.
Assume the standards labelled by `r ∩ s` are supported on `s`. If all maps to
the tested proper costandards vanish, a module filtered by quotients of the
allowed standards is supported on `s`. This also applies to quotients of
standard-filtered modules, even when the standards have infinite length.

For the comparison of nonzero maps to the costandard and proper costandard,
assume that no other allowed label is tied with the target and that the target
mark is monic if its label is allowed. Ties outside the flag are harmless.
Only the target and labels outside its weak lower set require injective ambient
modules. Essential embeddings outside its strict lower set may be chosen
independently of the marks.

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

/-- For an adapted preorder, standards have no first extensions to the proper costandard
at `j` for arbitrary marks. For each `k` with `¬ k < j`, the simple `D.L k` must embed
essentially in `E k`. Only `E j` and the modules `E k` with `¬ k ≤ j` need to be injective. -/
theorem ext_standardQuotient_properCostandard_eq_zero [Injective (E j)] (h : IsAdapted D)
    (hu : ∀ k, ¬ k < j → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ k, ¬ k ≤ j → Injective (E k))
    (x : Ext.{t} (standardQuotient D.P i) (properCostandard ι j) 1) : x = 0 := by
  by_cases hij : i < j
  · exact ext_standardQuotient_properCostandard_eq_zero_of_lt hu hij x
  have := h.isIso_pseudostandardComparison i
  refine ext_eq_zero_of_iso (asIso (pseudostandardComparison D.P i)).symm ?_ x
  -- No label in the target support is strictly above the source.
  refine @ext_standardQuotient_eq_zero_of_supportedOn R _ I (LE.ofLT I) i _ _ D ?_
  refine (D.supportedOn_le_supportedOn_iff _ _).mpr ?_ _ (supportedOn_properCostandard_of_mono j
    (fun k hk ↦ (hu k (fun h ↦ hk h.le)).imp fun _ ht ↦ ht.mono) hE)
  exact fun k hk ↦ LE.ofLT_le_iff.mpr fun hik ↦ hij (lt_of_lt_of_le hik hk)

/-- For an adapted preorder, a quotient of a standard has no first extensions to the
proper costandard at `i` if `i` lies outside the support of the kernel of the quotient map.
The marks are arbitrary. For each `k` with `¬ k < i`, the simple `D.L k` must embed essentially
in `E k`. Only `E i` and the modules `E k` with `¬ k ≤ i` need to be injective. -/
theorem ext_properCostandard_eq_zero_of_epi_standardQuotient
    [Injective (E i)] (h : IsAdapted D) {s : Set I}
    (hu : ∀ k, ¬ k < i → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ k, ¬ k ≤ i → Injective (E k))
    (hi : i ∉ s) {M : ModuleCat.{v} R} (q : standardQuotient D.P j ⟶ M) [Epi q]
    (hK : D.supportedOn s (kernel q))
    (x : Ext.{t} M (properCostandard ι i) 1) : x = 0 := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (kernelSequence_shortExact q) _ x
    (h.ext_standardQuotient_properCostandard_eq_zero hu hE _) (add_zero 1)
  have hy0 : Ext.addEquiv₀ y = 0 := zero_of_comp_mono (properCostandardι ι i)
    (D.hom_eq_zero_of_supportedOn (hu i (lt_irrefl i)).choose_spec hK hi _)
  have hy' : y = 0 := Ext.addEquiv₀.map_eq_zero_iff.mp hy0
  rw [hy', Ext.comp_zero] at hy
  exact hy.symm

end

/-- For an adapted preorder and any exact structure, let `M` have a flag by quotients
of standards labelled by `r`. Suppose the standards labelled by `r ∩ s` are supported
on `s`. Then `M` is supported on `s` if every map to a proper costandard at `i ∈ r \ s`
vanishes. Each tested mark `ι i` must be monic. The first-extension hypotheses at
each tested label require an essential embedding of `D.L k` in `E k` for `¬ k < i`
and injectivity of `E i` and of `E k` for `¬ k ≤ i`. -/
theorem supportedOn_of_hom_properCostandard_eq_zero_of_hasFiniteFlag
    (h : IsAdapted D) {s r : Set I}
    (hι : ∀ i ∈ r, i ∉ s → Mono (ι i)) (hI : ∀ i ∈ r, i ∉ s → Injective (E i))
    (hu : ∀ i ∈ r, i ∉ s → ∀ k, ¬ k < i → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ i ∈ r, i ∉ s → ∀ k, ¬ k ≤ i → Injective (E k))
    (hΔ : ∀ k ∈ r, k ∈ s → D.supportedOn s (standardQuotient D.P k))
    {B : ExactStructure (ModuleCat.{v} R)} {M : ModuleCat.{v} R}
    (hM : B.hasFiniteFlag (fun Y ↦ ∃ k ∈ r, ∃ q : standardQuotient D.P k ⟶ Y, Epi q) M)
    (hh : ∀ i ∈ r, i ∉ s → ∀ f : M ⟶ properCostandard ι i, f = 0) : D.supportedOn s M := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun Y ↦
    (∀ i ∈ r, i ∉ s → ∀ f : Y ⟶ properCostandard ι i, f = 0) → D.supportedOn s Y)
    (fun hZ _ ↦ (D.supportedOn s).prop_of_isZero hZ) ?_ hh
  rintro S hS ih ⟨k, hk, q, hq⟩ h₂
  have hs := B.shortExact_of_conflation hS
  by_cases hn : q = 0
  · have := hs.isIso_f_iff.mpr (IsZero.of_epi_eq_zero q hn)
    exact (D.supportedOn s).prop_of_iso (asIso S.f)
      (ih fun i hir hi f ↦ zero_of_epi_comp (inv S.f) (h₂ i hir hi _))
  -- A nonzero quotient retains the simple head, so its label is allowed.
  obtain ⟨p, -, he⟩ := (isEssentialEpi_standardHead D k le_rfl).exists_comp_eq_of_epi q hn
  have := he.epi
  have := hs.epi_g
  have hks : k ∈ s := by
    by_contra hks
    have := hι k hk hks
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero (properCostandardSocle ι k)
      (zero_of_epi_comp (S.g ≫ p) (h₂ k hk hks _)))
  refine (D.supportedOn s).prop_X₂_of_shortExact hs (ih ?_)
    ((D.supportedOn s).prop_of_epi q (hΔ k hk hks))
  intro i hir hi f
  have := hI i hir hi
  obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
    (h.ext_properCostandard_eq_zero_of_epi_standardQuotient (hu i hir hi) (hE i hir hi) hi q
      ((D.supportedOn s).prop_of_mono (kernel.ι q) (hΔ k hk hks))) f
  rw [← hg, h₂ i hir hi g, comp_zero]

/-- For an adapted preorder, a quotient of a module with a standard flag labelled
by `r` is supported on `s` if all its maps to proper costandards at `i ∈ r \ s` vanish
and the standards labelled by `r ∩ s` are supported on `s`. Each tested mark `ι i`
must be monic. The first-extension hypotheses at each tested label require an
essential embedding of `D.L k` in `E k` for `¬ k < i` and injectivity of `E i` and
of `E k` for `¬ k ≤ i`. -/
theorem supportedOn_of_hom_properCostandard_eq_zero (h : IsAdapted D) {s r : Set I}
    (hι : ∀ i ∈ r, i ∉ s → Mono (ι i)) (hI : ∀ i ∈ r, i ∉ s → Injective (E i))
    (hu : ∀ i ∈ r, i ∉ s → ∀ k, ¬ k < i → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ i ∈ r, i ∉ s → ∀ k, ¬ k ≤ i → Injective (E k))
    (hΔ : ∀ k ∈ r, k ∈ s → D.supportedOn s (standardQuotient D.P k))
    {X M : ModuleCat.{v} R}
    (hX : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P r) X)
    (π : X ⟶ M) [Epi π]
    (hh : ∀ i ∈ r, i ∉ s → ∀ f : M ⟶ properCostandard ι i, f = 0) : D.supportedOn s M := by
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
    hι hI hu hE hΔ hM hh

/-- For an adapted preorder, a module with a standard flag for any exact structure
admits a nonzero map to the proper costandard at `j` exactly when it admits one to
the costandard. Assume `D.L k` embeds essentially in `E k` for `¬ k < j`, and that
`E j` and the modules `E k` with `¬ k ≤ j` are injective. Among the allowed labels
`s`, only `j` may be tied with `j`. The mark at `j` must be monic if `j ∈ s`. -/
theorem exists_hom_properCostandard_ne_zero_iff (h : IsAdapted D) (j : I)
    [Injective (E j)] {s : Set I} (hι : j ∈ s → Mono (ι j))
    (hu : ∀ k, ¬ k < j → ∃ t : D.L k ⟶ E k, IsEssentialMono t)
    (hE : ∀ k, ¬ k ≤ j → Injective (E k))
    (hsingle : ∀ k ∈ s, k ≤ j → j ≤ k → k = j)
    {B : ExactStructure (ModuleCat.{v} R)} {M : ModuleCat.{v} R}
    (hM : B.hasFiniteFlag (standardObjects D.P s) M) :
    (∃ f : M ⟶ properCostandard ι j, f ≠ 0) ↔ ∃ f : M ⟶ costandard E j, f ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hj : D.supportedOn {k | k ≤ j} (D.L j) := (D.supportedOn_simple_iff _ _).mpr le_rfl
    let m := properCostandardToCostandard (ι := ι) (i := j) fun k hk f ↦
      D.hom_eq_zero_of_supportedOn (hu k (fun h ↦ hk h.le)).choose_spec hj hk (ι j ≫ f)
    exact ⟨f ≫ m, fun hz ↦ hf (zero_of_comp_mono m hz)⟩
  contrapose!
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun X ↦
    (∀ f : X ⟶ properCostandard ι j, f = 0) → ∀ g : X ⟶ costandard E j, g = 0)
    (fun hX _ g ↦ hX.eq_of_src g 0) ?_
  intro S hS ih h₃ hz g
  obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := B.shortExact_of_conflation hS
  -- The last factor cannot have label j, by the map through its simple head.
  have hkj : k ≠ j := by
    rintro rfl
    have := hs.epi_g
    have := hι hk
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero (properCostandardSocle ι k)
      (zero_of_epi_comp (S.g ≫ e.hom ≫ standardHead D k le_rfl) (hz _)))
  -- Maps to the proper costandard extend from the preceding stage.
  have hf : S.f ≫ g = 0 := by
    refine ih ?_ _
    intro f
    obtain ⟨u, he⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
      (ext_eq_zero_of_iso e (h.ext_standardQuotient_properCostandard_eq_zero hu hE)) f
    rw [← he, hz u, comp_zero]
  have pair := B.isKernelCokernelPair S hS
  have hd : pair.desc g hf = 0 := zero_of_epi_comp e.inv
    (hom_standardQuotient_costandard_eq_zero (i := k) (j := j) (E := E) D
      (fun _ ↦ hu j (lt_irrefl j)) (fun hn ↦ (hu k (fun h ↦ hn h.le)).imp fun _ ht ↦ ht.mono)
      (hE k) (fun h ↦ hkj (hsingle k hk h.1 h.2)) _)
  rw [← pair.g_desc g hf, hd, comp_zero]

end IsAdapted

end TauCeti.StratifiedAlgebras
