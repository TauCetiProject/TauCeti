/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Module.Generator
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Dimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Dimension
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Extensions
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Injective
import TauCeti.Algebra.Module.ProjectiveCover.Socle
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure
import TauCeti.Data.ENat.Lattice
import TauCeti.Data.ENat.Monoid
import TauCeti.RingTheory.Length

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

The long exact Ext sequence gives three dimension bounds for a short exact sequence.
These hold for arbitrary modules since finite good filtration dimension forces finite
length. A finitely generated generator realizes the supremum of the dimensions of
finitely generated modules. In particular, one can compute it on the regular module.

To see this directly, suppose the generator's dimension were strictly smaller than
the supremum. The generator would have finite length, so the chain bound would make
the supremum finite. Presenting each module as a quotient of a finite power of the
generator and applying the quotient bound would then put every dimension strictly
below the supremum, a contradiction.

## References

* B. Zhu and S. Caenepeel, [On good filtration dimensions for standardly
  stratified algebras](https://arxiv.org/abs/math/0209063v3), Definitions 1.2
  and 1.5, Lemma 1.3 and Theorem 2.5 (1) ↔ (3), for the standardly stratified case.
* The short exact sequence bounds follow the proofs for injective dimension in
  `Mathlib.CategoryTheory.Abelian.Injective.Dimension`.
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

/-- The good filtration dimensions of finite-length modules are uniformly bounded
when the injective hulls of the simples have finite length. -/
theorem iSup_goodFiltrationDimension_lt_top (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) :
    (⨆ (X : ModuleCat.{v} R) (_ : IsFiniteLength R X), goodFiltrationDimension ι X) < ⊤ := by
  have := D.finite
  let := Fintype.ofFinite I
  have hlt : Order.krullDim I < (Fintype.card I : WithBot ℕ∞) :=
    Order.krullDim_lt_coe_iff.mpr fun p ↦ p.length_lt_card
  exact (iSup₂_le fun X hX ↦ h.goodFiltrationDimension_le_krullDim hι hE (M := X) hX).trans_lt
    (hlt.trans_le le_top)

/-- Every finite-length module has finite good filtration dimension when the
injective hulls of the simples have finite length. -/
theorem goodFiltrationDimension_lt_top (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (hM : IsFiniteLength R M) :
    goodFiltrationDimension ι M < ⊤ :=
  (le_iSup₂_of_le M hM le_rfl).trans_lt (h.iSup_goodFiltrationDimension_lt_top hι hE)

/-- With finite-length injective hulls of the simples, good filtration dimension
is finite exactly on the finite-length modules. -/
theorem goodFiltrationDimension_lt_top_iff (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) :
    goodFiltrationDimension ι M < ⊤ ↔ IsFiniteLength R M :=
  ⟨isFiniteLength_of_goodFiltrationDimension_lt_top ι (fun i ↦
    (hE i).of_injective ((ModuleCat.mono_iff_injective (properCostandardι ι i)).mp inferInstance)),
    h.goodFiltrationDimension_lt_top hι hE⟩

/-- The strict bound in degree `d` detects finite length and vanishing of degree-`d`
extensions from the standards. In degree zero their simple heads detect nonzero socles. -/
theorem goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero
    [HasExt.{t} (ModuleCat.{v} R)] (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) :
    goodFiltrationDimension ι M < d ↔ IsFiniteLength R M ∧
      ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M d, x = 0 := by
  have hlen : goodFiltrationDimension ι M < d → IsFiniteLength R M :=
    fun hd ↦ (h.goodFiltrationDimension_lt_top_iff hι hE).mp (hd.trans_le le_top)
  cases d with
  | zero =>
    rw [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, goodFiltrationDimension_eq_bot_iff] at hlen ⊢
    refine ⟨fun hz ↦ ⟨hlen hz, fun i x ↦ (subsingleton_ext_of_isZero_right _ hz 0).elim x 0⟩,
      fun ⟨hM, he⟩ ↦ ?_⟩
    by_contra hn
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
    obtain ⟨i, f, hf, -⟩ := D.exists_hom_ne_zero_and_rightOrthogonal_Iio hn
    apply hf
    apply (comp_eq_zero_iff_of_epi (standardHead D i le_rfl)).mp
    apply (Ext.mk₀_bijective.{t} _ _).injective
    rw [Ext.mk₀_zero]
    exact he i _
  | succ n =>
    rw [Nat.cast_succ, ENat.WithBot.lt_add_one_iff] at hlen ⊢
    exact ⟨fun hd ↦ ⟨hlen hd, (h.goodFiltrationDimension_le_iff_ext_eq_zero hι hE (hlen hd)).mp hd⟩,
      fun ⟨hM, he⟩ ↦ (h.goodFiltrationDimension_le_iff_ext_eq_zero hι hE hM).mpr he⟩

/-- An arbitrary upper bound can be tested in the natural degrees strictly above it.
For the bound `⊥` this includes degree zero, and for `⊤` the test is vacuous. -/
theorem goodFiltrationDimension_le_iff_forall_isFiniteLength_and_ext_eq_zero
    [HasExt.{t} (ModuleCat.{v} R)] (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) {b : WithBot ℕ∞} :
    goodFiltrationDimension ι M ≤ b ↔ ∀ d : ℕ, b < d →
      IsFiniteLength R M ∧ ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M d, x = 0 := by
  simp_rw [← h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE]
  refine ⟨fun hle _ hd ↦ hle.trans_lt hd, fun hb ↦ ?_⟩
  cases b with
  | bot => simpa [WithBot.lt_zero_iff_eq_bot] using hb 0 (by simp)
  | coe k =>
    induction k using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      rw [WithBot.coe_natCast, ← ENat.WithBot.lt_add_one_iff, ← Nat.cast_succ]
      exact hb (n + 1) (by simp [ENat.WithBot.lt_add_one_iff])

section ShortExact

variable {S : ShortComplex (ModuleCat.{v} R)}

/-- In a short exact sequence, the middle term has good filtration dimension
at most the maximum of the two outer dimensions. -/
theorem goodFiltrationDimension_X₂_le_sup (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) (hS : S.ShortExact) :
    goodFiltrationDimension ι S.X₂ ≤
      goodFiltrationDimension ι S.X₁ ⊔ goodFiltrationDimension ι S.X₃ := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [h.goodFiltrationDimension_le_iff_forall_isFiniteLength_and_ext_eq_zero hι hE]
  simp only [sup_lt_iff, h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE]
  rintro n ⟨⟨h₁, e₁⟩, h₃, e₃⟩
  refine ⟨?_, fun i x ↦ ?_⟩
  · apply (ModuleCat.isFiniteLength_iff _).mp
    exact (ModuleCat.isFiniteLength R).prop_X₂_of_shortExact hS
      ((ModuleCat.isFiniteLength_iff _).mpr h₁) ((ModuleCat.isFiniteLength_iff _).mpr h₃)
  · obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS x (e₃ i _)
    rw [e₁ i y, Ext.zero_comp]

/-- The dimension of a submodule is bounded by the maximum of the ambient
dimension and the dimension of the quotient plus one. -/
theorem goodFiltrationDimension_X₁_le_sup (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) (hS : S.ShortExact) :
    goodFiltrationDimension ι S.X₁ ≤
      goodFiltrationDimension ι S.X₂ ⊔ (goodFiltrationDimension ι S.X₃ + 1) := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [h.goodFiltrationDimension_le_iff_forall_isFiniteLength_and_ext_eq_zero hι hE]
  intro d hd
  obtain ⟨h₂, h₃⟩ := sup_lt_iff.mp hd
  cases d with
  | zero =>
    rw [← h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE]
    rw [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, goodFiltrationDimension_eq_bot_iff] at h₂ ⊢
    have := hS.mono_f
    exact IsZero.of_mono S.f h₂
  | succ n =>
    rw [Nat.cast_succ, ENat.WithBot.lt_add_one_iff, ENat.WithBot.add_one_le_natCast_iff] at h₃
    obtain ⟨hl, e₂⟩ := (h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE).mp h₂
    have e₃ := ((h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE).mp h₃).2
    refine ⟨hl.of_injective ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f), fun i x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (e₂ i _) rfl
    rw [e₃ i y, Ext.zero_comp]

/-- The quotient dimension plus one is bounded by the maximum of the submodule
dimension and the ambient dimension plus one. This form also covers zero modules. -/
theorem goodFiltrationDimension_X₃_succ_le_sup (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i)) (hS : S.ShortExact) :
    goodFiltrationDimension ι S.X₃ + 1 ≤
      (goodFiltrationDimension ι S.X₂ + 1) ⊔ goodFiltrationDimension ι S.X₁ := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine le_of_forall_ge fun N ↦ ?_
  induction N with
  | bot =>
    have := hS.epi_g
    simpa [goodFiltrationDimension_eq_bot_iff] using fun h₂ _ ↦ IsZero.of_epi S.g h₂
  | coe N =>
    induction N with
    | top => simp
    | coe n =>
      rw [WithBot.coe_natCast, sup_le_iff, ENat.WithBot.add_one_le_natCast_iff,
        ENat.WithBot.add_one_le_natCast_iff]
      simp only [← ENat.WithBot.lt_add_one_iff, ← Nat.cast_succ,
        h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE]
      rintro ⟨⟨h₂, e₂⟩, -, e₁⟩
      refine ⟨h₂.of_surjective ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g), fun i x ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl (e₁ i _)
      rw [e₂ i y, Ext.zero_comp]

end ShortExact

/-- Passing to a summand of a finite power cannot increase good filtration dimension. -/
theorem goodFiltrationDimension_le_of_additiveClosure (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    {G : ModuleCat.{v} R} (hM : additiveClosure G M) :
    goodFiltrationDimension ι M ≤ goodFiltrationDimension ι G := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [h.goodFiltrationDimension_le_iff_forall_isFiniteLength_and_ext_eq_zero hι hE]
  simp only [h.goodFiltrationDimension_lt_iff_isFiniteLength_and_ext_eq_zero hι hE]
  rintro n ⟨hl, he⟩
  refine ⟨(ModuleCat.isFiniteLength_iff _).mp ?_, fun i ↦ ?_⟩
  · exact additiveClosure_le_iff.mpr ((ModuleCat.isFiniteLength_iff _).mpr hl) _ hM
  · exact ObjectProperty.extLeftOrthogonal_iff.mp
      (extLeftOrthogonal_additiveClosure_iff.mpr (subsingleton_of_forall_eq 0 (he i))) hM

/-- **Good filtration dimension on a generator.** A finitely generated generator
realizes the supremum of good filtration dimensions of all finitely generated modules.
If the generator has infinite length, both sides are `⊤`. -/
theorem iSup_goodFiltrationDimension_eq_of_isGenerator (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hE : ∀ i, IsFiniteLength R (E i))
    (G : ModuleCat.{v} R) [Module.IsGenerator R G] [Module.Finite R G] :
    (⨆ (X : ModuleCat.{v} R) (_ : Module.Finite R X), goodFiltrationDimension ι X) =
      goodFiltrationDimension ι G := by
  let b := ⨆ (X : ModuleCat.{v} R) (_ : Module.Finite R X), goodFiltrationDimension ι X
  refine le_antisymm ?_ (le_iSup₂_of_le G inferInstance le_rfl)
  by_contra! hlt
  -- A strict gap forces the generator, hence every finitely generated module, to have
  -- finite length. The chain bound then makes the supremum finite.
  have hG := (h.goodFiltrationDimension_lt_top_iff hι hE).mp (hlt.trans_le le_top)
  have hfin (n : ℕ) : IsFiniteLength R (Fin n → G) := IsFiniteLength.pi fun _ ↦ hG
  have hb : b < ⊤ := by
    refine lt_of_le_of_lt (iSup₂_le fun X hX ↦ ?_) (h.iSup_goodFiltrationDimension_lt_top hι hE)
    obtain ⟨n, p, hp⟩ := Module.IsGenerator.exists_surjective_of_finite (R := R) (M := G) X
    exact le_iSup₂_of_le X ((hfin n).of_surjective hp) le_rfl
  -- A presentation by copies of G shifts every dimension up by one within the same bound.
  have hbot : b ≠ ⊥ := ne_bot_of_gt hlt
  apply lt_irrefl b
  apply (ENat.WithBot.add_one_le_iff_of_ne_top hb.ne hbot).mp
  rw [add_comm, WithBot.add_iSup_enat]
  refine iSup_le fun X ↦ ?_
  rw [WithBot.add_iSup_enat]
  refine iSup_le fun hX ↦ ?_
  obtain ⟨n, p, hp⟩ := Module.IsGenerator.exists_surjective_of_finite (R := R) (M := G) X
  have hK := (hfin n).of_injective (LinearMap.ker p).injective_subtype
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hK).1
  have hadd := (additiveClosure G).prop_of_iso (ModuleCat.biproductIsoPi fun _ : Fin n ↦ G)
    (additiveClosure_biproduct n)
  rw [add_comm]
  refine (h.goodFiltrationDimension_X₃_succ_le_sup hι hE
    (LinearMap.shortExact_shortComplexKer hp)).trans (sup_le ?_ ?_)
  · exact (ENat.WithBot.add_one_le_iff_of_ne_top
      ((h.goodFiltrationDimension_lt_top hι hE (hfin n)).ne) hbot).mpr
        ((h.goodFiltrationDimension_le_of_additiveClosure hι hE hadd).trans_lt hlt)
  · exact le_iSup₂_of_le (ModuleCat.of R (LinearMap.ker p)) inferInstance le_rfl

/-- **Zhu–Caenepeel, Theorem 2.5 (1) ↔ (3).** The good filtration dimension
of the algebra is the good filtration dimension of the regular left module. -/
theorem iSup_goodFiltrationDimension_eq_regular {D : LabelledCovers.{u, u} R I}
    {E : I → ModuleCat.{u} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hE : ∀ i, IsFiniteLength R (E i)) :
    (⨆ (X : ModuleCat.{u} R) (_ : Module.Finite R X), goodFiltrationDimension ι X) =
      goodFiltrationDimension ι (ModuleCat.of R R) :=
  h.iSup_goodFiltrationDimension_eq_of_isGenerator hι hE (ModuleCat.of R R)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
