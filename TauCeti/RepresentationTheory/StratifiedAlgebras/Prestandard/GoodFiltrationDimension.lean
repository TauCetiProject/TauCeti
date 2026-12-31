/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Dimension
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Injective

/-!
# Good filtration dimension for prestandard stratifications

The good filtration dimension measures the length of a shortest coresolution
by modules with finite proper costandard flags. Above this dimension all extensions
from modules with a finite standard flag vanish.

For a finite-length module, vanishing of first extensions from standards detects
a proper costandard flag without any length assumption on the injective hulls.
If the injective hulls of all simples have finite length, vanishing in degree
`d + 1` detects good filtration dimension at most `d` for every natural `d`.
Embedding in finite-length injectives reduces each higher test to the first.
The maximum number of strict steps in a chain of strata then bounds the dimension.
These results apply in particular to finitely generated modules over Artin algebras.

## References

* B. Zhu and S. Caenepeel, [On good filtration dimensions for standardly
  stratified algebras](https://arxiv.org/abs/math/0209063v3), Definition 1.2
  and Lemma 1.3, for the standardly stratified case.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace TauCeti.StratifiedAlgebras

universe t u v w

namespace IsPrestandardlyStratified

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
  {M : ModuleCat.{v} R} {d : ℕ}

section Ext

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A coresolution bound implies vanishing above the bound from every module
with a finite standard flag. No length assumptions on the modules or the injective
hulls are required. -/
theorem ext_eq_zero_of_goodFiltrationDimension_le (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hd : goodFiltrationDimension ι M ≤ d)
    {q : ℕ} (hq : d < q) {s : Set I} {X : ModuleCat.{v} R}
    (hX : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) X)
    (x : Ext.{t} X M q) : x = 0 := by
  obtain ⟨n, hn, hr⟩ := (goodFiltrationDimension_le_iff ι).mp hd
  let P := (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s)
  refine ObjectProperty.extRightOrthogonal_iff.mp
    (P.extRightOrthogonal_of_hasFiniteCoresolutionOfLength hr ?_ (hn.trans_lt hq)) hX x
  intro Y hY
  refine ObjectProperty.positiveExtRightOrthogonal_iff.mpr fun k ↦
    ObjectProperty.extRightOrthogonal_iff.mpr ?_
  intro _ hZ
  exact h.ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects hι hZ hY

/-- Suppose the injective hulls of the simples have finite length. If the extensions
from standards in degree `d + 1` vanish, a finite-length module admits a length-`d`
coresolution by proper costandard flags. -/
theorem hasFiniteCoresolutionOfLength_hasFiniteFlag_properCostandardObjects_of_ext_eq_zero
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hE : ∀ i, IsFiniteLength R (E i)) (hM : IsFiniteLength R M)
    (he : ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M (d + 1), x = 0) :
    ((ExactStructure.abelian _).hasFiniteFlag
      (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength d (op M) := by
  induction d generalizing M with
  | zero =>
    exact .zero _ ((h.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι hM).mpr he)
  | succ d ih =>
    obtain ⟨J, f, hf, hJ, hlen⟩ := M.exists_mono_injective_of_isFiniteLength hM fun S hS ↦ by
      obtain ⟨i, ⟨e⟩⟩ := D.complete S
      have := (hι i).mono
      exact ⟨E i, e.hom ≫ ι i, inferInstance, inferInstance, hE i⟩
    have hs := cokernelSequence_shortExact f
    have hc := hlen.of_surjective ((ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance)
    refine .succ _ d hs.op ?_ (ih hc ?_)
    · exact (h.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero.{t} hι hlen).mpr
        fun _ x ↦ Ext.eq_zero_of_injective x
    · intro i
      let P := ObjectProperty.ofObj (standardQuotient D.P)
      refine ObjectProperty.extRightOrthogonal_iff.mp
        (ObjectProperty.extRightOrthogonal_prop_X₃_of_shortExact hs ?_
          (P.extRightOrthogonal_of_injective J d)) (X := standardQuotient D.P i) ⟨i⟩
      apply ObjectProperty.extRightOrthogonal_iff.mpr
      rintro _ ⟨j⟩
      exact he j

/-- **Single-degree criterion for good filtration dimension.** When the injective hulls
of the simples have finite length, a finite-length module satisfies the proposed bound
exactly when its extensions from standards vanish in the next degree. -/
theorem goodFiltrationDimension_le_iff_ext_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M ≤ d ↔
      ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M (d + 1), x = 0 :=
  ⟨fun hd i ↦ h.ext_eq_zero_of_goodFiltrationDimension_le hι hd (Nat.lt_succ_self d)
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (Set.mem_univ i))),
    fun he ↦ (goodFiltrationDimension_le_iff ι).mpr ⟨d, le_rfl,
      h.hasFiniteCoresolutionOfLength_hasFiniteFlag_properCostandardObjects_of_ext_eq_zero
        hι hE hM he⟩⟩

/-- For finite-length modules with finite-length injective hulls of the simples,
one can equivalently test all degrees above the bound. -/
theorem goodFiltrationDimension_le_iff_forall_ext_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M ≤ d ↔
      ∀ q > d, ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M q, x = 0 :=
  ⟨fun hd _ hq i ↦ h.ext_eq_zero_of_goodFiltrationDimension_le hι hd hq
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (Set.mem_univ i))),
    fun he ↦ (h.goodFiltrationDimension_le_iff_ext_eq_zero hι hE hM).mpr
      (he _ (Nat.lt_succ_self d))⟩

end Ext

/-- When the injective hulls of the simples have finite length, the maximum number
of strict steps in a chain of strata bounds the good filtration dimension of every
finite-length module. The empty label order has dimension `⊥`. -/
theorem goodFiltrationDimension_le_krullDim (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M ≤ Order.krullDim I := by
  let := HasExt.standard (ModuleCat.{v} R)
  cases hn : Order.krullDim I with
  | bot =>
    rw [le_bot_iff, goodFiltrationDimension_eq_bot_iff]
    have hI := Set.univ_eq_empty_iff.mpr (Order.krullDim_eq_bot_iff.mp hn)
    rw [← D.supportedOn_empty, ← hI, D.supportedOn_univ]
    trivial
  | coe k =>
    induction k using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      rw [WithBot.coe_natCast] at hn ⊢
      refine (h.goodFiltrationDimension_le_iff_ext_eq_zero hι hE hM).mpr fun i x ↦ ?_
      have := (projectiveDimension_le_iff _ n).mp
        ((h.projectiveDimension_standardQuotient_le_krullDim i).trans_eq hn)
      exact x.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl

/-- Every finite-length module has finite good filtration dimension when the
injective hulls of the simples have finite length. -/
theorem goodFiltrationDimension_lt_top (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M < ⊤ := by
  have := D.finite
  let := Fintype.ofFinite I
  have hlt : Order.krullDim I < (Fintype.card I : WithBot ℕ∞) :=
    Order.krullDim_lt_coe_iff.mpr fun p ↦ p.length_lt_card
  exact (h.goodFiltrationDimension_le_krullDim hι hE hM).trans_lt (hlt.trans_le le_top)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
