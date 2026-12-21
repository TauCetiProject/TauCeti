/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
public import TauCeti.Algebra.Module.ProjectiveCover.Ext
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Chains detected by extensions of simples

The two conditions of quasiheredity give the two halves of a chain argument.
Division endomorphism rings force the radical of a standard to have
strictly lower support. For finite-length standards, pulling an extension back to
the standard either detects
it there or lets us decrease both the degree and the label. The standard flags
of the projective kernels then let us increase the label at each remaining step.

Thus if `Extⁿ(L(i), L(j))` is nonzero, some label admits two strictly increasing
chains ending at `i` and `j` whose lengths add to `n`. The two chains may overlap.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} {i j : I} {N : ModuleCat.{v} R} {n : ℕ}

namespace HasDivisionStandardEnds

/-- Under the division condition, every composition factor of the kernel of the
standard head map has strictly lower label. -/
theorem supportedOn_ker_standardHead (h : HasDivisionStandardEnds D) (i : I) :
    D.supportedOn {j | j < i}
      (ModuleCat.of R (LinearMap.ker (standardHead D i le_rfl).hom)) := by
  let K := LinearMap.ker (standardHead D i le_rfl).hom
  let k : ModuleCat.of R K ⟶ standardQuotient D.P i := ModuleCat.ofHom K.subtype
  have : Mono k := (ModuleCat.mono_iff_injective k).mpr K.injective_subtype
  have hK := (D.supportedOn {j | j ≤ i}).prop_of_mono k (supportedOn_standardQuotient D i)
  rw [D.supportedOn_iff]
  intro j hj f
  by_contra hf
  have hji : j ≤ i := D.mem_of_supportedOn_of_ne_zero hK f hf
  obtain rfl : j = i := hji.eq_of_not_lt hj
  obtain ⟨g, hg, -⟩ := existsUnique_standardQuotientπ_comp_eq D.P _ _
    ((D.supportedOn_iff _ _).mp hK) f
  have hne : g ≫ k ≠ 0 := by
    intro hz
    rw [(comp_eq_zero_iff_of_mono k).mp hz, comp_zero] at hg
    exact hf hg.symm
  have hi := ((hasDivisionStandardEnds_def D).mp h _).2 _ hne
  apply (isIso_iff_comp_standardHead_ne_zero D _ le_rfl _).mp hi
  have hk : k ≫ standardHead D _ le_rfl = 0 := ModuleCat.hom_ext (LinearMap.comp_ker_subtype _)
  rw [Category.assoc, hk, comp_zero]

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- An extension of a simple which vanishes on the standard comes from a nonzero
extension in one lower degree at a strictly lower simple. -/
theorem exists_lt_ext_ne_zero
    [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]
    (h : HasDivisionStandardEnds D)
    {x : Ext.{t} (D.L i) N (n + 1)} (hx : x ≠ 0)
    (he : (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _) = 0) :
    ∃ j, j < i ∧ ∃ y : Ext.{t} (D.L j) N n, y ≠ 0 := by
  have hS := LinearMap.shortExact_shortComplexKer
    ((ModuleCat.epi_iff_surjective (standardHead D i le_rfl)).mp inferInstance)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N x he (add_comm 1 n)
  apply D.exists_simple_ext_ne_zero_of_supportedOn (h.supportedOn_ker_standardHead i) (x := y)
  intro hzero
  rw [hzero, Ext.comp_zero] at hy
  exact hx hy.symm

variable
  [∀ i, IsNoetherian R (standardQuotient D.P i)]
  [∀ i, IsArtinian R (standardQuotient D.P i)]

/-- A nonzero extension from a simple can be detected on a standard after
descending a strict chain from the original label. Each descent costs one degree. -/
theorem exists_series_of_ext_ne_zero (h : HasDivisionStandardEnds D)
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ (p : LTSeries I) (b : ℕ), p.last = i ∧ p.length + b = n ∧
      ∃ y : Ext.{t} (standardQuotient D.P p.head) N b, y ≠ 0 := by
  induction n generalizing i with
  | zero =>
    refine ⟨RelSeries.singleton _ i, 0, rfl, rfl,
      (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _), ?_⟩
    exact fun he ↦ hx (Ext.precomp_mk₀_injective_of_epi N (standardHead D i le_rfl)
      (he.trans (map_zero _).symm))
  | succ n ih =>
    by_cases he : (Ext.mk₀ (standardHead D i le_rfl)).comp x (zero_add _) = 0
    · obtain ⟨j, hji, y, hy⟩ := h.exists_lt_ext_ne_zero hx he
      obtain ⟨p, b, rfl, hab, hz⟩ := ih hy
      refine ⟨p.snoc i hji, b, RelSeries.last_snoc .., ?_, ?_⟩
      · rw [RelSeries.snoc_length]
        omega
      · rwa [RelSeries.head_snoc]
    · exact ⟨RelSeries.singleton _ i, n + 1, rfl, zero_add _, _, he⟩

end HasDivisionStandardEnds

namespace IsQuasihereditary

variable [HasExt.{t} (ModuleCat.{v} R)]
  [∀ i, IsNoetherian R (standardQuotient D.P i)]
  [∀ i, IsArtinian R (standardQuotient D.P i)]

/-- A nonzero extension from a simple gives a descending chain from its label
and an ascending chain from the same minimum to a standard mapping nontrivially
to the target. Their combined length is the degree of the extension. -/
theorem exists_chains_of_ext_ne_zero (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 := by
  obtain ⟨hs, he⟩ := (isQuasihereditary_def D).mp h
  obtain ⟨p, b, hi, hab, y, hy⟩ := he.exists_series_of_ext_ne_zero hx
  obtain ⟨d, hd, hd₀, hf⟩ := hs.exists_strictMono_of_ext_ne_zero hy
  exact ⟨p, LTSeries.mk b d hd, hd₀.symm, hi, hab, hf⟩

/-- Nonzero Ext between simples forces two chains from a common lower bound,
with prescribed endpoints and total length. -/
theorem exists_chains_of_simple_ext_ne_zero (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) (D.L j) n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ q.last = j ∧
      p.length + q.length = n := by
  obtain ⟨p, q, he, hi, hn, f, hf⟩ := h.exists_chains_of_ext_ne_zero hx
  exact ⟨p, q, he, hi,
    of_not_not fun hne ↦ hf (hom_standardQuotient_simple_eq_zero D _ hne f), hn⟩

end IsQuasihereditary

end TauCeti.StratifiedAlgebras
