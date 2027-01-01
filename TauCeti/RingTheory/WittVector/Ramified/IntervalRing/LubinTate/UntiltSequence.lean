/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Divisor
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology

/-!
# The fundamental exact sequence of an untilt on global sections

Let `B = B_[r,q r]` be the ring of functions on the fundamental relative period annulus
(`TauCeti.RamifiedWittVector.IntervalRing`), and for `a : O` let `E(a)` be the space of functions
`b ∈ B` with `φ(b) = a b` (`TauCeti.RamifiedWittVector.frobeniusEigenspace`). For `a = πⁿ` these are
the global sections of `O(n)` on the relative Fargues–Fontaine curve; they extend uniquely to all
larger annuli by `TauCeti.RamifiedWittVector.bijOn_intervalRingRestrict_frobeniusEigenspace`.

Let `Θ(y) ∈ E(π)` be the section of `O(1)` attached to an element `y`, and let `ξ` be the
distinguished element which generates its divisor
(`TauCeti.RamifiedWittVector.associated_teichmullerSeries_distinguishedElement`). If the exponent
`ρ` of `ξ` satisfies `r < ρ < q r`, then `ξ` is a unit on the boundary circle of the annulus. If
moreover `A⁺` contains `{f < 1}` and its `q`-power map is surjective, then `B ⧸ (ξ)` is the untilt
defined by `ξ`
(`TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`).
This file proves that the sequence

`0 → E(a) → E(π a) → B ⧸ (ξ)`,

given by multiplication by `Θ(y)` and by reduction modulo `ξ`, is exact. For `a = πⁿ` this is the
sequence of global sections of `0 → O(n) → O(n + 1) → O_{S♯} → 0`, the twist by `O(n)` of the
sequence of Fargues and Scholze. For `n > 0` the last map is surjective because `H¹(O(n)) = 0`. For
`n = 0` it need not be surjective, and the sequence continues with `H¹(O)`. The sequence of sheaves
on the curve is not constructed here.

The middle term is computed on the boundary circle. If `Θ(y) d ∈ E(π a)`, then
`π Θ(y) φ(d) = π a Θ(y) d` there, and `π Θ(y)` is a unit. In the same way, two sections of `O(1)`
with divisor `ξ` differ by a unit `e` with `φ(e) = e`, that is by a unit of `H⁰(O)`. This is the
uniqueness in the description of untilts as sections of `O(1)` up to units.

## Main definitions

* `TauCeti.RamifiedWittVector.eigenspaceMul`: multiplication by an eigenvector, as an `O`-linear
  map `E(a) → E(a' a)`.
* `TauCeti.RamifiedWittVector.eigenspaceMk`: the `O`-linear map `E(a) → B ⧸ I`.

## Main results

* `TauCeti.RamifiedWittVector.exact_eigenspaceMul_eigenspaceMk`,
  `TauCeti.RamifiedWittVector.eigenspaceMk_surjective`: exactness for an arbitrary eigenvector
  without zeros on the boundary circle.
* `TauCeti.RamifiedWittVector.associated_iff_exists_units_mem_frobeniusEigenspace`: eigenvectors
  with the same divisor.
* `TauCeti.RamifiedWittVector.span_teichmullerSeries_eq`: the zero locus of `Θ(y)` is that of `ξ`.
* `TauCeti.RamifiedWittVector.associated_distinguishedElement_iff_exists_units`: the sections of
  `O(1)` with the zero locus of `ξ` are the multiples of `Θ(y)` by units of `H⁰(O)`.
* `TauCeti.RamifiedWittVector.eigenspaceMul_teichmullerSeries_injective`,
  `TauCeti.RamifiedWittVector.exact_eigenspaceMul_teichmullerSeries`,
  `TauCeti.RamifiedWittVector.eigenspaceMk_distinguishedElement_surjective`: the exact sequence of
  the untilt defined by `ξ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions II.2.3 and II.2.4, pp. 60–61.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open Ideal (span)

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r ρ : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r}

local notation "q" => Nat.card (ResidueField O)

/-- The exponent `q r` is positive. -/
local notation "qr" => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O)))
  (hr.trans_le (le_refl r))

/-- The functions on the boundary circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr qr

/-- The eigenspaces of the Frobenius on the fundamental annulus. -/
local notation "E" => frobeniusEigenspace hpow hπ hc hr (le_refl r)

/-! ### Multiplication by an eigenvector -/

section Eigenvector

/-- Multiplication by an eigenvector `ϑ` of the Frobenius for the eigenvalue `a'`, as an `O`-linear
map from the eigenspace for `a` to the eigenspace for `a' a`. -/
noncomputable def eigenspaceMul {ϑ : B₁} {a' : O} (hϑ : ϑ ∈ E a') (a : O) :
    E a →ₗ[O] E (a' * a) :=
  (LinearMap.mulLeft O ϑ).restrict fun _ ↦ mul_mem_frobeniusEigenspace hϑ

@[simp]
theorem coe_eigenspaceMul {ϑ : B₁} {a a' : O} (hϑ : ϑ ∈ E a') (b : E a) :
    (eigenspaceMul hϑ a b : B₁) = ϑ * b :=
  (rfl)

/-- Multiplication by an eigenvector is injective if the eigenvector is a nonzerodivisor. -/
theorem eigenspaceMul_injective {ϑ : B₁} {a' : O} (hϑ : ϑ ∈ E a') (hreg : ϑ ∈ nonZeroDivisors B₁)
    (a : O) : Function.Injective (eigenspaceMul hϑ a) := fun _ _ h ↦
  Subtype.ext <| (mul_cancel_left_mem_nonZeroDivisors hreg).1 (congrArg Subtype.val h)

variable (hpow hπ hc hr) in
/-- Reduction modulo an ideal `I` of `B_[r,q r]`, as an `O`-linear map on the eigenspace for `a`. -/
noncomputable def eigenspaceMk (I : Ideal B₁) (a : O) : E a →ₗ[O] B₁ ⧸ I :=
  (Ideal.Quotient.mkₐ O I).toLinearMap.domRestrict (E a)

@[simp]
theorem eigenspaceMk_apply {a : O} (I : Ideal B₁) (b : E a) :
    eigenspaceMk hpow hπ hc hr I a b = Ideal.Quotient.mk I b :=
  (rfl)

/-- **Exactness in the middle.** Let `ϑ` be an eigenvector of the Frobenius for the eigenvalue `a'`
which has no zeros on the boundary circle. An eigenvector for the eigenvalue `a' a` is divisible by
`ϑ` exactly when it is `ϑ` times an eigenvector for `a`. -/
theorem exact_eigenspaceMul_eigenspaceMk {ϑ : B₁} {a' : O} (hϑ : ϑ ∈ E a')
    (hunit : IsUnit (boundaryRestrict hpow hπ hc hr ϑ)) (a : O) :
    Function.Exact (eigenspaceMul hϑ a) (eigenspaceMk hpow hπ hc hr (span {ϑ}) (a' * a)) := by
  refine fun b ↦ ⟨fun hb ↦ ?_, ?_⟩
  · rw [eigenspaceMk_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hb
    obtain ⟨d, hd⟩ := hb
    exact ⟨⟨d, (mul_mem_frobeniusEigenspace_iff hϑ hunit).1 (hd ▸ b.property)⟩,
      Subtype.ext hd.symm⟩
  · rintro ⟨d, rfl⟩
    rw [eigenspaceMk_apply, Ideal.Quotient.eq_zero_iff_mem, coe_eigenspaceMul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϑ)

/-- **Surjectivity from the vanishing of `H¹`.** Let `ϑ` be as in
`exact_eigenspaceMul_eigenspaceMk`. If every function on the boundary circle is of the form
`φ(x) - a x` for a function `x` on the fundamental annulus, then every function is congruent modulo
`ϑ` to an eigenvector for the eigenvalue `a' a`. -/
theorem eigenspaceMk_surjective {ϑ : B₁} {a a' : O} (hϑ : ϑ ∈ E a')
    (hunit : IsUnit (boundaryRestrict hpow hπ hc hr ϑ))
    (hsurj : Function.Surjective fun x : B₁ ↦
      boundaryFrobenius hpow hπ hc hr x - a • boundaryRestrict hpow hπ hc hr x) :
    Function.Surjective (eigenspaceMk hpow hπ hc hr (span {ϑ}) (a' * a)) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  have ha' := isUnit_algebraMap_of_mem_frobeniusEigenspace hϑ hunit
  rw [mem_frobeniusEigenspace, ← boundaryFrobenius_apply, ← boundaryRestrict_apply] at hϑ
  -- Correct `b` by a multiple `ϑ d`, where `φ(d) - a d` is prescribed.
  obtain ⟨d, hd⟩ := (ha'.mul hunit).dvd (a := algebraMap O B₀ (a' * a) *
    boundaryRestrict hpow hπ hc hr b - boundaryFrobenius hpow hπ hc hr b)
  obtain ⟨d, rfl⟩ := hsurj d
  refine ⟨⟨b + ϑ * d, mem_frobeniusEigenspace.2 ?_⟩, ?_⟩
  · rw [← boundaryFrobenius_apply, ← boundaryRestrict_apply]
    simp only [map_add, map_mul, hϑ, Algebra.smul_def] at hd ⊢
    linear_combination -hd
  · rw [eigenspaceMk_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϑ)

/-- **Eigenvectors with the same divisor.** Let `ϑ` and `ϑ'` be eigenvectors of the Frobenius for
the same eigenvalue, such that `ϑ` has no zeros on the boundary circle. They have the same divisor
exactly when `ϑ' = ϑ e` for a unit `e` which is invariant under the Frobenius. -/
theorem associated_iff_exists_units_mem_frobeniusEigenspace {ϑ ϑ' : B₁} {a' : O} (hϑ : ϑ ∈ E a')
    (hϑ' : ϑ' ∈ E a') (hunit : IsUnit (boundaryRestrict hpow hπ hc hr ϑ)) :
    Associated ϑ ϑ' ↔ ∃ e : (B₁)ˣ, (e : B₁) ∈ E 1 ∧ ϑ * e = ϑ' := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, ?_, he⟩, fun ⟨e, _, he⟩ ↦ ⟨e, he⟩⟩
  rw [← mul_mem_frobeniusEigenspace_iff hϑ hunit, mul_one, he]
  exact hϑ'

end Eigenvector

/-! ### The exact sequence of the divisor of a Teichmüller series -/

variable [PerfectRing A (Nat.card (ResidueField O))] {A' : Subalgebra O A}
  (hA' : ∀ a ∈ A', f a ≤ 1) {g : PowerSeries O}
  (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) g) {ε : PowerSeries O →ₐ[O] A'}

/-- The Teichmüller series on the fundamental annulus. -/
local notation "Θ" => teichmullerSeries hpow hπ hc hr qr

/-- The distinguished element which generates the divisor of `Θ(ε(X))`. -/
local notation "ξ" => IsLubinTateSeries.distinguishedElement
  (hlog.isLubinTateSeries_natCard_residueField Fact.out Fact.out) ε

/-- The function on the fundamental annulus defined by `ξ`. -/
local notation "ιξ" => toIntervalRing hpow hπ hc hr qr hA' ξ

include hA' hlog

/-- On the fundamental annulus `Θ(y)` is a unit times `ξ`, if the exponent `ρ` of `ξ` satisfies
`r < ρ < q r`. -/
private theorem associated_teichmullerSeries_toIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (hrρ : r < ρ) (hρr : ρ < q * r) :
    Associated (Θ (ε .X : A)) ιξ := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hq₀ := one_pos.trans hq
  exact associated_teichmullerSeries_distinguishedElement hA' hlog h hρr
    (hρr.trans (lt_mul_of_one_lt_left (mul_pos hq₀ hr) hq))
    (hrρ.trans (lt_mul_of_one_lt_left (hr.trans hrρ) hq)) (by gcongr)

/-- **The zero locus of the section `Θ(y)` of `O(1)` is that of `ξ`**: the two functions
generate the same ideal of `B_[r,q r]`. -/
theorem span_teichmullerSeries_eq (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ)
    (hρr : ρ < q * r) : span {Θ (ε .X : A)} = span {ιξ} :=
  have h := associated_teichmullerSeries_toIntervalRing hA' hlog h hrρ hρr
  le_antisymm (Ideal.span_singleton_le_span_singleton.2 h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.2 h.dvd)

/-- The section `Θ(y)` has no zeros on the boundary circle. -/
theorem isUnit_boundaryRestrict_teichmullerSeries (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ)
    (hρr : ρ < q * r) :
    IsUnit (boundaryRestrict hpow hπ hc hr (Θ (ε .X : A))) := by
  refine ((associated_teichmullerSeries_toIntervalRing hA' hlog h hrρ hρr).map
    (boundaryRestrict hpow hπ hc hr)).symm.isUnit ?_
  rw [boundaryRestrict_apply, intervalRingRestrict_toIntervalRing]
  exact h.isUnit_toIntervalRing hpow hπ hc hr hr hA' (by simpa using hrρ.ne')

/-- **The fundamental exact sequence, injectivity**: multiplication by `Θ(y)` is injective. -/
theorem eigenspaceMul_teichmullerSeries_injective (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ)
    (hρr : ρ < q * r) (a : O) :
    Function.Injective (eigenspaceMul (r := r) (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
      (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A)) a) := by
  refine eigenspaceMul_injective (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A)) ?_ a
  obtain ⟨e, he⟩ := (associated_teichmullerSeries_toIntervalRing (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) hA' hlog h hrρ hρr).symm
  rw [← he]
  exact mul_mem (h.isDistinguished.toIntervalRing_mem_nonZeroDivisors ..)
    e.isUnit.mem_nonZeroDivisors

/-- **The fundamental exact sequence, exactness in the middle**: an eigenvector for the eigenvalue
`π a` vanishes modulo `ξ` exactly when it is `Θ(y)` times an eigenvector for the eigenvalue `a`. -/
theorem exact_eigenspaceMul_teichmullerSeries (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ)
    (hρr : ρ < q * r) (a : O) :
    Function.Exact (eigenspaceMul (teichmullerSeries_mem_frobeniusEigenspace (ε .X : A)) a)
      (eigenspaceMk hpow hπ hc hr (span {ιξ}) (π * a)) := by
  rw [← span_teichmullerSeries_eq hA' hlog h hrρ hρr]
  exact exact_eigenspaceMul_eigenspaceMk _
    (isUnit_boundaryRestrict_teichmullerSeries hA' hlog h hrρ hρr) a

/-- **The fundamental exact sequence, surjectivity**: for `m > 0`, every element of
`B_[r,q r] ⧸ (ξ)` is the class of an eigenvector for the eigenvalue `π ^ (m + 1)`. -/
theorem eigenspaceMk_distinguishedElement_surjective (h : IsDistinguishedAt f c ρ ξ) (hrρ : r < ρ)
    (hρr : ρ < q * r) {m : ℕ} (hm : 0 < m) :
    Function.Surjective (eigenspaceMk hpow hπ hc hr (span {ιξ}) (π * π ^ m)) := by
  rw [← span_teichmullerSeries_eq hA' hlog h hrρ hρr]
  exact eigenspaceMk_surjective (teichmullerSeries_mem_frobeniusEigenspace _)
    (isUnit_boundaryRestrict_teichmullerSeries hA' hlog h hrρ hρr)
    (boundaryFrobenius_sub_smul_boundaryRestrict_surjective hm)

/-- **Sections of `O(1)` with the same zero locus.** An eigenvector `ϑ'` for the eigenvalue `π`
has the same divisor as `ξ` exactly when it is `Θ(y)` times a unit `e` which is invariant under
the Frobenius. -/
theorem associated_distinguishedElement_iff_exists_units (h : IsDistinguishedAt f c ρ ξ)
    (hrρ : r < ρ) (hρr : ρ < q * r) {ϑ' : B₁} (hϑ' : ϑ' ∈ E π) :
    Associated ιξ ϑ' ↔ ∃ e : (B₁)ˣ, (e : B₁) ∈ E 1 ∧ Θ (ε .X : A) * e = ϑ' := by
  rw [← associated_iff_exists_units_mem_frobeniusEigenspace
    (teichmullerSeries_mem_frobeniusEigenspace _) hϑ'
    (isUnit_boundaryRestrict_teichmullerSeries hA' hlog h hrρ hρr)]
  have h := associated_teichmullerSeries_toIntervalRing (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) hA' hlog h hrρ hρr
  exact ⟨h.trans, h.symm.trans⟩

end TauCeti.RamifiedWittVector
