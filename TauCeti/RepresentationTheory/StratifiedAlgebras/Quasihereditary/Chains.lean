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

private theorem chains (h : IsQuasihereditary D)
    (hd : ∀ i, IsFiniteLength R (standardQuotient D.P i) ∨
      (IsSemiprimaryRing R ∧ EnoughInjectives (ModuleCat.{v} R)))
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 := by
  obtain ⟨hs, he⟩ := (isQuasihereditary_def D).mp h
  obtain ⟨p, b, hi, hab, y, hy⟩ := he.exists_series_of_ext_ne_zero hd hx
  obtain ⟨d, hd, hd₀, hf⟩ := hs.exists_strictMono_of_ext_ne_zero hy
  exact ⟨p, LTSeries.mk b d hd, hd₀.symm, hi, hab, hf⟩

/-- Finite-length standards suffice even when the ring is not small in the
module universe and enough injectives are unavailable. -/
theorem exists_chains_of_ext_ne_zero_of_finiteLength (h : IsQuasihereditary D)
    (hf : ∀ i, IsFiniteLength R (standardQuotient D.P i))
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 :=
  h.chains (fun i ↦ Or.inl (hf i)) hx

variable [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)]

/-- A nonzero extension from a simple gives a descending chain from its label
and an ascending chain from the same minimum to a standard mapping nontrivially
to the target. Their combined length is the degree of the extension. -/
theorem exists_chains_of_ext_ne_zero (h : IsQuasihereditary D)
    {x : Ext.{t} (D.L i) N n} (hx : x ≠ 0) :
    ∃ p q : LTSeries I, p.head = q.head ∧ p.last = i ∧ p.length + q.length = n ∧
      ∃ f : standardQuotient D.P q.last ⟶ N, f ≠ 0 :=
  h.chains (fun _ ↦ Or.inr ⟨inferInstance, inferInstance⟩) hx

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
