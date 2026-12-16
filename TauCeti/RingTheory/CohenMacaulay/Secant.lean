/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LocalCohomology.AnnihilatorProduct
public import TauCeti.RingTheory.KrullDimension.Secant
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Module

/-!
# CM-secant sequences and completion to parameters

A CM-secant sequence on a finite module over a Noetherian local ring is a secant sequence
whose terminal quotient is Cohen–Macaulay and whose entries belong to the products of the
annihilators of the local cohomology of the preceding prefix quotients, below their support
dimensions. The intermediate quotients need not be Cohen–Macaulay. In particular, a prefix
of a CM-secant sequence need not be CM-secant.

This file defines `TauCeti.IsCMSecant`, gives its empty-list and recursive characterizations,
and proves invariance under linear equivalence and concatenation with a CM-secant sequence
on the terminal quotient. Every secant sequence on a Cohen–Macaulay module is CM-secant.
Consequently every CM-secant sequence on a nonzero finite module extends to a CM-secant
system of parameters. This extension allows arguments about partial parameter sequences
to be reduced to full systems of parameters without assuming the original module is
Cohen–Macaulay.

## References

* K. Česnavičius, *Macaulayfication of Noetherian schemes*, Duke Math. J. 170 (2021),
  arXiv:1810.04493v2, Definition 3.1(ii) and Remarks 3.3–3.4.
-/

public section

open Module IsLocalRing RingTheory.Sequence localCohomology

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] [IsLocalRing R]
  (M : Type u) [AddCommGroup M] [Module R M]
  {N : Type u} [AddCommGroup N] [Module R N]

/-- A CM-secant sequence is secant, has Cohen–Macaulay terminal quotient, and has each entry
in the local-cohomology annihilator product of the preceding prefix quotient, with cutoff
its support dimension. The natural cutoff is supplied together with its dimension equality;
no bottom or infinite dimension is converted to a natural number. -/
@[mk_iff]
structure IsCMSecant (rs : List R) : Prop where
  /-- Each entry belongs to the maximal ideal and strictly lowers support dimension. -/
  isSecant : IsSecant M rs
  /-- Only the terminal quotient is required to be Cohen–Macaulay. -/
  isCohenMacaulay : Module.IsCohenMacaulay R (prefixQuotient M rs)
  /-- Each entry lies in the annihilator product of the preceding quotient. -/
  exists_mem_annihilatorProduct : ∀ i (hi : i < rs.length), ∃ d : ℕ,
    supportDim R (prefixQuotient M (rs.take i)) = (d : WithBot ℕ∞) ∧
      rs[i] ∈ annihilatorProduct (maximalIdeal R) (prefixQuotient M (rs.take i)) d

variable {M}

/-- CM-secancy is invariant under linear equivalence. -/
theorem _root_.LinearEquiv.isCMSecant_iff (e : M ≃ₗ[R] N) {rs : List R} :
    IsCMSecant M rs ↔ IsCMSecant N rs := by
  have hdim (ts : List R) := supportDim_eq_of_equiv (prefixQuotient.congr ts e)
  have hann (ts : List R) (d : ℕ) :=
    (prefixQuotient.congr ts e).annihilatorProduct_eq (maximalIdeal R) d
  simp only [TauCeti.isCMSecant_iff, e.isSecant_iff,
    (prefixQuotient.congr rs e).isCohenMacaulay_iff, hdim, hann]

/-- The empty list is CM-secant precisely when the original module is Cohen–Macaulay. -/
@[simp]
theorem isCMSecant_nil_iff : IsCMSecant M ([] : List R) ↔ Module.IsCohenMacaulay R M := by
  simp [isCMSecant_iff, IsSecant.nil, (prefixQuotient.nilEquiv M).isCohenMacaulay_iff]

/-- A nonempty CM-secant sequence starts with a secant element in the annihilator product;
its tail is CM-secant on the quotient by that element. -/
theorem isCMSecant_cons_iff (r : R) (rs : List R) :
    IsCMSecant M (r :: rs) ↔ r ∈ maximalIdeal R ∧
      supportDim R (QuotSMulTop r M) < supportDim R M ∧
      (∃ d : ℕ, supportDim R M = (d : WithBot ℕ∞) ∧
        r ∈ annihilatorProduct (maximalIdeal R) M d) ∧
      IsCMSecant (QuotSMulTop r M) rs := by
  have head : (∃ d : ℕ,
      supportDim R (prefixQuotient M ([] : List R)) = (d : WithBot ℕ∞) ∧
        r ∈ annihilatorProduct (maximalIdeal R) (prefixQuotient M ([] : List R)) d) ↔
      ∃ d : ℕ, supportDim R M = (d : WithBot ℕ∞) ∧
        r ∈ annihilatorProduct (maximalIdeal R) M d := by
    simp only [supportDim_prefixQuotient_nil,
      (prefixQuotient.nilEquiv M).annihilatorProduct_eq]
  have tail (i : ℕ) (hi : i < rs.length) : (∃ d : ℕ,
      supportDim R (prefixQuotient M ((r :: rs).take (i + 1))) = (d : WithBot ℕ∞) ∧
        rs[i]'hi ∈ annihilatorProduct (maximalIdeal R)
          (prefixQuotient M ((r :: rs).take (i + 1))) d) ↔
      ∃ d : ℕ, supportDim R (prefixQuotient (QuotSMulTop r M) (rs.take i)) =
          (d : WithBot ℕ∞) ∧
        rs[i]'hi ∈ annihilatorProduct (maximalIdeal R)
          (prefixQuotient (QuotSMulTop r M) (rs.take i)) d := by
    rw [List.take_succ_cons]
    simp_rw [supportDim_prefixQuotient_cons,
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r (rs.take i)).annihilatorProduct_eq]
  constructor
  · intro h
    obtain ⟨hr, hdim, hsec⟩ := (isSecant_cons_iff r rs).1 h.isSecant
    have hh := h.exists_mem_annihilatorProduct 0 (by simp)
    simp_rw [List.take_zero, List.getElem_cons_zero] at hh
    refine ⟨hr, hdim, head.1 hh, ⟨hsec,
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).isCohenMacaulay_iff.1
        h.isCohenMacaulay, ?_⟩⟩
    intro i hi
    have ht := h.exists_mem_annihilatorProduct (i + 1) (by simpa using hi)
    simp_rw [List.getElem_cons_succ] at ht
    exact (tail i hi).1 ht
  · rintro ⟨hr, hdim, hann, htail⟩
    refine ⟨(isSecant_cons_iff r rs).2 ⟨hr, hdim, htail.isSecant⟩,
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).isCohenMacaulay_iff.2
        htail.isCohenMacaulay, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp_rw [List.take_zero, List.getElem_cons_zero]
      exact head.2 hann
    | succ i =>
      simpa only [List.getElem_cons_succ] using
        (tail i (by simpa using hi)).2 (htail.exists_mem_annihilatorProduct i (by simpa using hi))

/-- The singleton criterion includes the Cohen–Macaulay condition on the quotient, rather
than on the original module. -/
theorem isCMSecant_singleton_iff (r : R) :
    IsCMSecant M [r] ↔ r ∈ maximalIdeal R ∧
      supportDim R (QuotSMulTop r M) < supportDim R M ∧
      (∃ d : ℕ, supportDim R M = (d : WithBot ℕ∞) ∧
        r ∈ annihilatorProduct (maximalIdeal R) M d) ∧
      Module.IsCohenMacaulay R (QuotSMulTop r M) := by
  simp [isCMSecant_cons_iff]

/-- On the zero module, exactly the empty list is CM-secant. -/
@[simp]
theorem isCMSecant_iff_eq_nil [Subsingleton M] {rs : List R} : IsCMSecant M rs ↔ rs = [] := by
  refine ⟨fun h => isSecant_iff_eq_nil.1 h.isSecant, ?_⟩
  rintro rfl
  exact isCMSecant_nil_iff.2 isCohenMacaulay_of_subsingleton

/-- A CM-secant sequence can be continued by a CM-secant sequence on its terminal quotient. -/
theorem IsCMSecant.append {rs qs : List R} (h : IsCMSecant M rs)
    (hq : IsCMSecant (prefixQuotient M rs) qs) : IsCMSecant M (rs ++ qs) := by
  induction rs generalizing M with
  | nil =>
    simpa using (prefixQuotient.nilEquiv M).isCMSecant_iff.1 hq
  | cons r rs ih =>
    obtain ⟨hr, hdim, hann, htail⟩ := (isCMSecant_cons_iff r rs).1 h
    rw [List.cons_append, isCMSecant_cons_iff]
    exact ⟨hr, hdim, hann, ih htail
      ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).isCMSecant_iff.1 hq)⟩

section Noetherian

variable [IsNoetherianRing R] [Module.Finite R M]

/-- Every secant list on a finite Cohen–Macaulay module is CM-secant: each successive quotient
is Cohen–Macaulay and each annihilator product is the unit ideal. -/
theorem _root_.Module.IsCohenMacaulay.isCMSecant (hM : Module.IsCohenMacaulay R M)
    {rs : List R} (h : IsSecant M rs) : IsCMSecant M rs := by
  induction rs generalizing M with
  | nil => exact isCMSecant_nil_iff.2 hM
  | cons r rs ih =>
    obtain ⟨hr, hdim, htail⟩ := (isSecant_cons_iff r rs).1 h
    have : Nontrivial M := (supportDim_ne_bot_iff_nontrivial R M).1 (ne_bot_of_gt hdim)
    obtain ⟨d, hd⟩ := exists_supportDim_eq_natCast (R := R) (M := M)
    exact (isCMSecant_cons_iff r rs).2 ⟨hr, hdim,
      ⟨d, hd, by rw [hM.annihilatorProduct_eq_top hd]; exact Submodule.mem_top⟩,
      ih (hM.quotSMulTop hdim) htail⟩

/-- A CM-secant sequence on a nonzero finite module extends to a CM-secant system of
parameters: the terminal quotient of the extended list has support dimension zero. -/
theorem IsCMSecant.exists_append [Nontrivial M] {rs : List R} (h : IsCMSecant M rs) :
    ∃ qs : List R, IsCMSecant M (rs ++ qs) ∧
      supportDim R (prefixQuotient M (rs ++ qs)) = 0 := by
  have := prefixQuotient.nontrivial_of_forall_mem_maximalIdeal M h.isSecant.mem_maximalIdeal
  obtain ⟨qs, hqs, hdim⟩ :=
    exists_isSecant_supportDim_eq_zero (R := R) (M := prefixQuotient M rs)
  exact ⟨qs, h.append (h.isCohenMacaulay.isCMSecant hqs),
    (supportDim_eq_of_equiv (prefixQuotient.appendEquiv M rs qs)).trans hdim⟩

end Noetherian

end TauCeti
