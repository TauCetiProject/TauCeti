/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Chains
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Chains

/-!
# Chains detected by extensions of simples

Division endomorphisms give descent from a simple to a standard. The standard
flags of the projective kernels then give ascent from that standard. For a
nonzero degree-`n` extension between simples this gives two strictly increasing
chains with a common minimum, the prescribed endpoints and total length `n`.
The two chains may overlap.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} {i j : I} {N : ModuleCat.{v} R} {n : ℕ}

namespace IsQuasihereditary

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- A nonzero extension from a simple gives a descending chain from its label
and an ascending chain from the same minimum to a standard mapping nontrivially
to the target, assuming detection on standard head kernels. Their combined
length is the degree of the extension. -/
theorem exists_chains_of_ext_ne_zero_of_detection (h : IsQuasihereditary D)
    (hd : ∀ (i : I) {n : ℕ}
      {y : Ext.{t} (ModuleCat.of R (LinearMap.ker (standardHead D i le_rfl).hom)) N n},
      D.supportedOn {j | j < i} (ModuleCat.of R (LinearMap.ker (standardHead D i le_rfl).hom)) →
      y ≠ 0 → ∃ j, j < i ∧ ∃ z : Ext.{t} (D.L j) N n, z ≠ 0)
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 := by
  obtain ⟨hs, he⟩ := (isQuasihereditary_def D).mp h
  obtain ⟨p, b, hi, hab, y, hy⟩ := he.exists_series_of_ext_ne_zero hd hx
  obtain ⟨d, hd, hd₀, hf⟩ := hs.exists_strictMono_of_ext_ne_zero hy
  exact ⟨p, LTSeries.mk b d hd, hd₀.symm, hi, hab, hf⟩

/-- Over a semiprimary ring, nonzero Ext between simples forces two chains
from a common lower bound with prescribed endpoints and total length. -/
theorem exists_chains_of_simple_ext_ne_zero_of_isSemiprimaryRing
    [Small.{v} R] [IsSemiprimaryRing R] (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) (D.L j) n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ q.last = j ∧
      p.length + q.length = n := by
  obtain ⟨p, q, he, hi, hn, f, hf⟩ := h.exists_chains_of_ext_ne_zero_of_detection
    (fun _ {_} {_} hs hy ↦ D.exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing hs hy) hx
  exact ⟨p, q, he, hi,
    of_not_not fun hne ↦ hf (hom_standardQuotient_simple_eq_zero D _ hne f), hn⟩

variable
  [∀ i, IsNoetherian R (standardQuotient D.P i)]
  [∀ i, IsArtinian R (standardQuotient D.P i)]

/-- A nonzero extension from a simple gives a descending chain from its label
and an ascending chain from the same minimum to a standard mapping nontrivially
to the target. Their combined length is the degree of the extension. -/
theorem exists_chains_of_ext_ne_zero (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 :=
  h.exists_chains_of_ext_ne_zero_of_detection
    (fun _ {_} {_} hs hy ↦ D.exists_simple_ext_ne_zero_of_supportedOn hs hy) hx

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
