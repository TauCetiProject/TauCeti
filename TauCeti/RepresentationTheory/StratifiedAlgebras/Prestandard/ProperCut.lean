/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
import TauCeti.Algebra.Module.ProjectiveCover.Ext
import TauCeti.Algebra.Module.ProjectiveCover.HomDetection
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Detecting lower sets by proper costandards

A set supports its standards and proper costandards exactly when Hom and first
extensions from its proper costandards to the others vanish. Only standards and
proper costandards indexed by the set are assumed to have finite length.

Write C for the proper costandards. When Hom and first extensions from the
C's in a set to the other C's vanish, we transfer the same vanishing to the
simple socles. The obstruction lies in degree two on the quotient by the
socle. That quotient has strictly lower support. At each step the standard
head sequence gives the degree-two vanishing needed for subsequent steps.

The argument works within a prestandard stratification, without a second
stratification on the opposite ring.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras.IsPrestandardlyStratified

universe t u v w

variable {R : Type u} [Ring R] {I : Type w}
  {D : LabelledCovers.{u, v} R I} {E : I → ModuleCat.{v} R}
  {ι : ∀ i, D.L i ⟶ E i}

private theorem exists_ne_zero_to_properCostandard [LT I] (i : I) (hι : Mono (ι i)) :
    ∃ f : D.L i ⟶ properCostandard ι i, f ≠ 0 :=
  ⟨properCostandardSocle ι i, fun e ↦ Simple.not_isZero _ (IsZero.of_mono_eq_zero _ e)⟩

variable [Preorder I] [∀ i, Injective (E i)]
  [HasExt.{t} (ModuleCat.{v} R)] {s : Set I} {j i : I}

private theorem simple_ext_one (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hi : i ∉ s)
    (hΔ : D.supportedOn s (standardQuotient D.P j))
    (x : Ext.{t} (D.L j) (properCostandard ι i) 1) : x = 0 := by
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (standardHead D j le_rfl))
    inferInstance inferInstance
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs _ x
    (h.ext_standardQuotient_properCostandard_eq_zero hι _) (add_zero 1)
  have hy0 := D.hom_eq_zero_of_supportedOn (isEssentialMono_properCostandardSocle ι i (hι i))
    ((D.supportedOn s).prop_of_mono (kernel.ι (standardHead D j le_rfl)) hΔ) hi
    (Ext.addEquiv₀ y)
  have hy' : y = 0 := Ext.addEquiv₀.map_eq_zero_iff.mp hy0
  rw [hy', Ext.comp_zero] at hy
  exact hy.symm

private theorem simple_ext_two (h : IsPrestandardlyStratified D)
    (hlen : IsFiniteLength R (standardQuotient D.P j))
    (hι : ∀ i, IsEssentialMono (ι i))
    (hΔ : D.supportedOn s (standardQuotient D.P j))
    (he : ∀ k ∈ s, k ≤ j → ∀ y : Ext.{t} (D.L k) (properCostandard ι i) 1, y = 0)
    (x : Ext.{t} (D.L j) (properCostandard ι i) 2) : x = 0 := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hlen
  let p := standardHead D j le_rfl
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p)
    inferInstance inferInstance
  have inj := (ModuleCat.mono_iff_injective (kernel.ι p)).mp inferInstance
  have := isNoetherian_of_injective _ inj
  have := isArtinian_of_injective _ inj
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs _ x
    (h.ext_standardQuotient_properCostandard_eq_zero hι _) (show 1 + 1 = 2 from rfl)
  have hm : D.supportedOn (s ∩ Set.Iic j) (kernel p) := by
    refine (D.supportedOn _).prop_of_mono (kernel.ι p) ?_
    rw [D.supportedOn_inter]
    exact ⟨hΔ, supportedOn_standardQuotient D j⟩
  have hy0 : y = 0 := by
    by_contra hy'
    obtain ⟨k, hk, z, hz⟩ := D.exists_simple_ext_ne_zero_of_supportedOn hm hy'
    exact hz (he k hk.1 hk.2 z)
  rw [hy0, Ext.comp_zero] at hy
  exact hy.symm

private theorem simple_ext_of_lower (hlen : IsFiniteLength R (properCostandard ι j))
    (hι : ∀ i, IsEssentialMono (ι i))
    (hh : ∀ i ∉ s, ∀ f : properCostandard ι j ⟶ properCostandard ι i, f = 0)
    (he : ∀ i ∉ s, ∀ x : Ext.{t} (properCostandard ι j) (properCostandard ι i) 1, x = 0)
    (ih : ∀ k < j, k ∈ s → ∀ i ∉ s,
      (∀ x : Ext.{t} (D.L k) (properCostandard ι i) 1, x = 0) ∧
      ∀ x : Ext.{t} (D.L k) (properCostandard ι i) 2, x = 0)
    (hi : i ∉ s) (x : Ext.{t} (D.L j) (properCostandard ι i) 1) : x = 0 := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hlen
  have := (hι j).mono
  let a := properCostandardSocle ι j
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel a)
    inferInstance inferInstance
  have surj := (ModuleCat.epi_iff_surjective (cokernel.π a)).mp inferInstance
  have := isNoetherian_of_surjective (cokernel.π a).hom (LinearMap.range_eq_top.mpr surj)
  have := isArtinian_of_surjective _ (cokernel.π a).hom surj
  have hl : D.supportedOn (Set.Iio j) (cokernel a) :=
    (D.supportedOn_iff _ _).mpr fun k hk ↦ hom_cokernel_properCostandardSocle_eq_zero (hι k) hk
  have hm : D.supportedOn s (cokernel a) := by
    refine D.supportedOn_of_hom_eq_zero (C := properCostandard ι)
      (fun k _ ↦ exists_ne_zero_to_properCostandard (ι := ι) k (hι k).mono)
      (fun k hk f ↦ (comp_eq_zero_iff_of_epi (cokernel.π a)).mp (hh k hk _)) ?_
    rintro k hk ⟨f, hf⟩ l hl'
    exact (ih k (D.mem_of_supportedOn_of_ne_zero hl f hf) hk l hl').1
  have hb : D.supportedOn (s ∩ Set.Iio j) (cokernel a) := by
    rw [D.supportedOn_inter]
    exact ⟨hm, hl⟩
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hs _ x (show 1 + 1 = 2 from rfl)
    (by
      by_contra hx
      obtain ⟨k, hk, z, hz⟩ := D.exists_simple_ext_ne_zero_of_supportedOn hb hx
      exact hz ((ih k hk.2 hk.1 i hi).2 z))
  rw [he i hi y, Ext.comp_zero] at hy
  exact hy.symm

private theorem simple_ext_pair (h : IsPrestandardlyStratified D)
    (hlen : ∀ k ∈ s, IsFiniteLength R (standardQuotient D.P k) ∧
      IsFiniteLength R (properCostandard ι k))
    (hι : ∀ i, IsEssentialMono (ι i))
    (hv : ∀ i ∉ s, ∀ j ∈ s,
      (∀ f : properCostandard ι j ⟶ properCostandard ι i, f = 0) ∧
      ∀ x : Ext.{t} (properCostandard ι j) (properCostandard ι i) 1, x = 0)
    (j : I) (hj : j ∈ s) (i : I) (hi : i ∉ s) :
    (∀ x : Ext.{t} (D.L j) (properCostandard ι i) 1, x = 0) ∧
    ∀ x : Ext.{t} (D.L j) (properCostandard ι i) 2, x = 0 := by
  have : Finite I := D.finite
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hlen j hj).1
    have he (k : I) (hk : k ∈ s) (hkj : k ≤ j) (l : I) (hl : l ∉ s) :
        ∀ x : Ext.{t} (D.L k) (properCostandard ι l) 1, x = 0 :=
      simple_ext_of_lower (hlen k hk).2 hι (fun a ha ↦ (hv a ha k hk).1)
        (fun a ha ↦ (hv a ha k hk).2)
        (fun b hb ↦ ih b (lt_of_lt_of_le hb hkj)) hl
    have hΔ : D.supportedOn s (standardQuotient D.P j) := by
      refine D.supportedOn_of_hom_eq_zero (C := properCostandard ι)
        (fun k _ ↦ exists_ne_zero_to_properCostandard (ι := ι) k (hι k).mono)
        (fun l hl ↦ hom_standardQuotient_properCostandard_eq_zero hι
          (fun e : j = l ↦ hl (e ▸ hj))) ?_
      rintro k hk ⟨f, hf⟩
      exact he k hk (D.mem_of_supportedOn_of_ne_zero (supportedOn_standardQuotient D j) f hf)
    exact ⟨he j hj le_rfl i hi,
      h.simple_ext_two (hlen j hj).1 hι hΔ (fun k hk hkj ↦ he k hk hkj i hi)⟩

/-- A set supports its standards and proper costandards exactly when all maps and
first extensions from its proper costandards to those outside the set vanish.
Only the standards and proper costandards inside the set need have finite length. -/
theorem supportedOn_iff_properCostandard_vanishing (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (s : Set I)
    (hlen : ∀ k ∈ s, IsFiniteLength R (standardQuotient D.P k) ∧
      IsFiniteLength R (properCostandard ι k)) :
    (∀ j ∈ s, D.supportedOn s (standardQuotient D.P j) ∧
      D.supportedOn s (properCostandard ι j)) ↔
    ∀ i ∉ s, ∀ j ∈ s,
      (∀ f : properCostandard ι j ⟶ properCostandard ι i, f = 0) ∧
      ∀ x : Ext.{t} (properCostandard ι j) (properCostandard ι i) 1, x = 0 := by
  constructor
  · intro hs i hi j hj
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hlen j hj).2
    refine ⟨D.hom_eq_zero_of_supportedOn (isEssentialMono_properCostandardSocle ι i (hι i))
      (hs j hj).2 hi, fun x ↦ ?_⟩
    by_contra hx
    obtain ⟨k, hk, y, hy⟩ := D.exists_simple_ext_ne_zero_of_supportedOn (hs j hj).2 hx
    exact hy (h.simple_ext_one hι hi (hs k hk).1 y)
  · intro hv j hj
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hlen j hj).1
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (hlen j hj).2
    have he (k : I) (hk : k ∈ s) (i : I) (hi : i ∉ s) :=
      (h.simple_ext_pair hlen hι hv k hk i hi).1
    exact ⟨D.supportedOn_of_hom_eq_zero (C := properCostandard ι)
      (fun k _ ↦ exists_ne_zero_to_properCostandard (ι := ι) k (hι k).mono)
      (fun i hi ↦ hom_standardQuotient_properCostandard_eq_zero hι
        (fun e : j = i ↦ hi (e ▸ hj))) (fun k hk _ ↦ he k hk),
      D.supportedOn_of_hom_eq_zero (C := properCostandard ι)
        (fun k _ ↦ exists_ne_zero_to_properCostandard (ι := ι) k (hι k).mono)
        (fun i hi ↦ (hv i hi j hj).1) (fun k hk _ ↦ he k hk)⟩

end TauCeti.StratifiedAlgebras.IsPrestandardlyStratified
