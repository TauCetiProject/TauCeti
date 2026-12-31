/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.Data.ENat.LeastBound
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Injective
import TauCeti.Algebra.Module.ProjectiveCover.Support

/-!
# Good filtration dimension for prestandard stratifications

The good filtration dimension measures the length of a shortest coresolution
by modules with finite proper costandard flags.

For a finite-length module it suffices to test extensions from standards in
one degree. The degree-one case is the proper costandard flag criterion.
When the injective hulls of the simples have finite length, embedding in
finite-length injectives reduces every higher test to that case. The maximum
number of strict steps in a chain of strata then bounds the dimension. These
results apply in particular to finitely generated modules over Artin algebras.

## References

* B. Zhu and S. Caenepeel, [On good filtration dimensions for standardly
  stratified algebras](https://arxiv.org/abs/math/0209063v3), Definition 1.2
  and Lemma 1.3, for the standardly stratified case.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  {M N : ModuleCat.{v} R} {d : ℕ}

section Dimension

variable [LT I] (ι : ∀ i, L i ⟶ E i)

open scoped Classical in
/-- The least length of a coresolution by proper costandard flags, with value
`⊥` on zero modules and `⊤` if no finite coresolution exists. -/
noncomputable def goodFiltrationDimension (M : ModuleCat.{v} R) : WithBot ℕ∞ :=
  if IsZero M then ⊥ else
    ↑(leastENatBound fun n ↦ ((ExactStructure.abelian _).hasFiniteFlag
      (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength n (op M))

/-- Only the zero object has good filtration dimension `⊥`. -/
@[simp]
theorem goodFiltrationDimension_eq_bot_iff :
    goodFiltrationDimension ι M = ⊥ ↔ IsZero M := by
  simp [goodFiltrationDimension]

/-- A natural bound means that some coresolution has at most that length. -/
theorem goodFiltrationDimension_le_iff :
    goodFiltrationDimension ι M ≤ d ↔
      ∃ n ≤ d, ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength n (op M) := by
  rw [goodFiltrationDimension, ← WithBot.coe_natCast]
  split
  · next hM =>
      exact iff_of_true bot_le ⟨0, Nat.zero_le _, .zero _ (ObjectProperty.prop_of_isZero _ hM.op)⟩
  · rw [WithBot.coe_le_coe, leastENatBound_le_iff]

/-- A natural value is the least coresolution length for a nonzero module. -/
theorem goodFiltrationDimension_eq_natCast_iff :
    goodFiltrationDimension ι M = d ↔ ¬ IsZero M ∧
      IsLeast {n : ℕ | ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolutionOfLength n (op M)} d := by
  rw [goodFiltrationDimension, ← WithBot.coe_natCast]
  split
  · next hM => simp [hM]
  · next hM =>
      rw [WithBot.coe_inj, leastENatBound_eq_natCast_iff, and_iff_right hM]
      exact ⟨fun ⟨hd, hlt⟩ ↦ ⟨hd, fun m hm ↦ le_of_not_gt fun h ↦ hlt m h hm⟩,
        fun ⟨hd, hl⟩ ↦ ⟨hd, fun _ h hm ↦ h.not_ge (hl hm)⟩⟩

/-- Dimension at most zero is precisely the proper costandard flag condition. -/
@[simp]
theorem goodFiltrationDimension_le_zero_iff :
    goodFiltrationDimension ι M ≤ 0 ↔
      (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι Set.univ) M := by
  rw [← Nat.cast_zero (R := WithBot ℕ∞), goodFiltrationDimension_le_iff]
  simp [← ObjectProperty.hasFiniteResolutionOfLength.property]

/-- Infinite good filtration dimension detects the absence of a finite coresolution. -/
@[simp]
theorem goodFiltrationDimension_eq_top_iff :
    goodFiltrationDimension ι M = ⊤ ↔
      ¬ ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).op.hasFiniteResolution (op M) := by
  rw [goodFiltrationDimension, ObjectProperty.hasFiniteResolution_iff]
  split
  · next hM =>
      exact iff_of_false bot_ne_top (not_not.mpr
        ⟨0, .zero _ (ObjectProperty.prop_of_isZero _ hM.op)⟩)
  · rw [← WithBot.coe_top, WithBot.coe_inj, leastENatBound_eq_top_iff, not_exists]

/-- Good filtration dimension is invariant under isomorphism of the module. -/
theorem goodFiltrationDimension_eq_of_iso (e : M ≅ N) :
    goodFiltrationDimension ι M = goodFiltrationDimension ι N := by
  rw [goodFiltrationDimension, goodFiltrationDimension, e.isZero_iff]
  congr 3
  exact funext fun _ ↦ propext (ObjectProperty.prop_iff_of_iso _ e.symm.op)

end Dimension

namespace IsPrestandardlyStratified

variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ i, D.L i ⟶ E i}
  [∀ i, Injective (E i)]

section Ext

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A coresolution bound implies vanishing above the bound, without any
length assumptions on the module or the injective hulls. -/
theorem ext_eq_zero_of_goodFiltrationDimension_le (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hd : goodFiltrationDimension ι M ≤ d)
    {q : ℕ} (hq : d < q) (i : I) (x : Ext.{t} (standardQuotient D.P i) M q) : x = 0 := by
  obtain ⟨n, hn, hr⟩ := (goodFiltrationDimension_le_iff ι).mp hd
  let P := ObjectProperty.ofObj (standardQuotient D.P)
  refine ObjectProperty.extRightOrthogonal_iff.mp
    (P.extRightOrthogonal_of_hasFiniteCoresolutionOfLength hr ?_ (hn.trans_lt hq))
    (X := standardQuotient D.P i) ⟨i⟩ x
  intro Y hY
  refine ObjectProperty.positiveExtRightOrthogonal_iff.mpr fun k ↦
    ObjectProperty.extRightOrthogonal_iff.mpr ?_
  rintro _ ⟨j⟩
  exact h.ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects hι
    ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      (standardObjects_standardQuotient D.P (Set.mem_univ j))) hY

/-- If the extensions from standards in degree `d + 1` vanish, a finite-length
module admits a length-`d` coresolution by proper costandard flags. -/
theorem hasFiniteCoresolutionOfLength_properCostandardObjects_of_ext_eq_zero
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

/-- **Single-degree criterion for good filtration dimension.** For finite-length
modules it suffices to test the first degree above the proposed bound. -/
theorem goodFiltrationDimension_le_iff_ext_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M ≤ d ↔
      ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M (d + 1), x = 0 :=
  ⟨fun hd ↦ h.ext_eq_zero_of_goodFiltrationDimension_le hι hd (Nat.lt_succ_self d),
    fun he ↦ (goodFiltrationDimension_le_iff ι).mpr ⟨d, le_rfl,
      h.hasFiniteCoresolutionOfLength_properCostandardObjects_of_ext_eq_zero hι hE hM he⟩⟩

/-- The equivalent test in all degrees above the bound. -/
theorem goodFiltrationDimension_le_iff_forall_ext_eq_zero (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M ≤ d ↔
      ∀ q > d, ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M q, x = 0 :=
  ⟨fun hd _ hq ↦ h.ext_eq_zero_of_goodFiltrationDimension_le hι hd hq,
    fun he ↦ (h.goodFiltrationDimension_le_iff_ext_eq_zero hι hE hM).mpr
      (he _ (Nat.lt_succ_self d))⟩

end Ext

/-- The maximum number of strict steps in a chain of strata bounds the good
filtration dimension. The empty label order has dimension `⊥`. -/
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
