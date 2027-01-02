/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Eigenspaces of the Frobenius on relative period annuli

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`). The Frobenius `φ` maps `B_[q r, q s]` to `B_[r,s]`, so
for a function `b` on the annulus with exponents in `[r, q s]` the equation `φ(b) = a b` makes sense
on the annulus with exponents in `[r, s]`. This file defines the eigenspace of these functions `b`
for an eigenvalue `a : O`, and shows that it is preserved by restriction to smaller annuli and by
maps of coefficient algebras. Restriction is even bijective: the equation `φ(b) = a b` gives the
values of `b` on a larger annulus, as `φ⁻¹(a b)` for larger and as `a⁻¹ φ(b)` for smaller exponents.
For `a = π` the eigenspace is determined in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace`.

## Main definitions

* `TauCeti.RamifiedWittVector.frobeniusEigenspace`: the functions `b` with `φ(b) = a b`.

## Main results

* `TauCeti.RamifiedWittVector.mem_frobeniusEigenspace_iff_boundaryFrobenius_eq`: the equation of
  the eigenspace on the fundamental annulus with exponents in `[r, q r]`, in terms of the two
  boundary maps.
* `RamifiedWittVector.norm_intervalRingFrobenius_sub_algebraMap_mul_intervalRingRestrict_le`: an
  element close to an eigenvector almost satisfies the equation of the eigenspace.
* `TauCeti.RamifiedWittVector.intervalRingRestrict_mem_frobeniusEigenspace`,
  `TauCeti.RamifiedWittVector.intervalRingMap_mem_frobeniusEigenspace`: restriction and maps of
  coefficient algebras preserve eigenvectors.
* `TauCeti.RamifiedWittVector.mul_mem_frobeniusEigenspace`: products of eigenvectors are
  eigenvectors for the product of the eigenvalues.
* `TauCeti.RamifiedWittVector.norm_intervalRingRestrict_of_mem_frobeniusEigenspace`: an eigenvector
  attains its norm on the inner boundary circle.
* `TauCeti.RamifiedWittVector.bijOn_intervalRingRestrict_frobeniusEigenspace`: eigenvectors extend
  uniquely to larger annuli.
* `TauCeti.RamifiedWittVector.eq_zero_of_forall_norm_le_of_intervalRingFrobenius_eq`: a family of
  functions on all annuli with `φ(b) = a b`, for `a` in the maximal ideal of `O`, vanishes if it is
  bounded independently of the annulus.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.2, where
  the global sections of `O(1)` are the functions on the relative period domain with `φ(b) = π b`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hrs : r ≤ s)

local notation "q" => Nat.card (ResidueField O)

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-- Multiplication by `q` increases positive exponents. -/
local notation "≤q*" hr:max => le_mul_of_one_le_left (le_of_lt hr)
  (Iff.mpr Nat.one_le_cast (Nat.card_pos (α := ResidueField O)))

/-- Multiplication by `q` preserves inequalities of exponents. -/
local notation "mono" hrs:max =>
  mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (Nat.card (ResidueField O)))

/-- **The eigenspace of the Frobenius** `φ` on the functions on the annulus with exponents in
`[r, q s]`, for an eigenvalue `a : O`: the functions `b` with `φ(b) = a b` on the annulus with
exponents in `[r, s]`, where `φ(b)` is the image of the restriction of `b` to `[q r, q s]`. -/
noncomputable def frobeniusEigenspace (a : O) : Submodule O B[hr, q*(hr.trans_le hrs)] :=
  LinearMap.eqLocus
    ((intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)).toLinearMap ∘ₗ
      ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) (≤q*hr) (mono hrs)
        le_rfl).restrictScalars O).toLinearMap)
    (a • ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) le_rfl hrs
      (≤q*(hr.trans_le hrs))).restrictScalars O).toLinearMap)

variable {hpow hπ hc hr hrs}

/-- The defining property of the eigenspace: `φ(b) = a b` on the annulus with exponents in
`[r, s]`. -/
theorem mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusEigenspace hpow hπ hc hr hrs a ↔
      intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
          (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b) =
        algebraMap O _ a *
          intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) b := by
  rw [frobeniusEigenspace, LinearMap.mem_eqLocus]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    AlgHom.restrictScalars_apply, Algebra.smul_def]

/-- On the fundamental annulus with exponents in `[r, q r]`, the eigenspace is defined by the
equation `φ(b) = a ρ(b)` between the two maps `TauCeti.RamifiedWittVector.boundaryFrobenius` and
`TauCeti.RamifiedWittVector.boundaryRestrict` to the functions on the boundary circle. -/
theorem mem_frobeniusEigenspace_iff_boundaryFrobenius_eq {a : O} {b : B[hr, q*hr]} :
    b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl a ↔
      boundaryFrobenius hpow hπ hc hr b = algebraMap O _ a * boundaryRestrict hpow hπ hc hr b := by
  rw [mem_frobeniusEigenspace, boundaryFrobenius_apply, boundaryRestrict_apply]

/-- **An element close to an eigenvector is almost an eigenvector**: if `φ(b) = a b` on the annulus
with exponents in `[r, s]`, then the norm of `φ(g) - a g` on this annulus is at most the distance of
`g` and `b`. -/
theorem norm_intervalRingFrobenius_sub_algebraMap_mul_intervalRingRestrict_le {a : O}
    {b : B[hr, q*(hr.trans_le hrs)]} (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a)
    (g : B[hr, q*(hr.trans_le hrs)]) :
    ‖intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
        (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl g) -
      algebraMap O _ a *
        intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) g‖ ≤ ‖g - b‖ := by
  rw [← sub_sub_sub_cancel_right _ _ (algebraMap O _ a *
    intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) b), ← mul_sub, ← map_sub]
  nth_rw 1 [← mem_frobeniusEigenspace.1 hb]
  rw [← map_sub, ← map_sub]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_intervalRingFrobenius _).trans_le (norm_intervalRingRestrict_le ..)
  · exact (norm_mul_le_of_le (norm_algebraMap_intervalRing_le_one a)
      (norm_intervalRingRestrict_le ..)).trans_eq (one_mul _)

/-- An element close to an eigenvector is almost an eigenvector, on the fundamental annulus: if
`φ(b) = a ρ(b)`, then the norm of `φ(g) - a ρ(g)` is at most the distance of `g` and `b`. -/
theorem norm_boundaryFrobenius_sub_algebraMap_mul_boundaryRestrict_le {a : O} {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl a) (g : B[hr, q*hr]) :
    ‖boundaryFrobenius hpow hπ hc hr g - algebraMap O _ a * boundaryRestrict hpow hπ hc hr g‖ ≤
      ‖g - b‖ := by
  simpa only [boundaryFrobenius_apply, boundaryRestrict_apply] using
    norm_intervalRingFrobenius_sub_algebraMap_mul_intervalRingRestrict_le hb g

/-- The function `1` is an eigenvector of the Frobenius for the eigenvalue `1`. -/
@[simp]
theorem one_mem_frobeniusEigenspace_one : 1 ∈ frobeniusEigenspace hpow hπ hc hr hrs 1 := by
  simp [mem_frobeniusEigenspace]

/-- The product of eigenvectors of the Frobenius for the eigenvalues `a` and `a'` is an eigenvector
for the eigenvalue `a a'`. -/
theorem mul_mem_frobeniusEigenspace {a a' : O} {b b' : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a)
    (hb' : b' ∈ frobeniusEigenspace hpow hπ hc hr hrs a') :
    b * b' ∈ frobeniusEigenspace hpow hπ hc hr hrs (a * a') := by
  rw [mem_frobeniusEigenspace]
  simp only [map_mul, mem_frobeniusEigenspace.1 hb, mem_frobeniusEigenspace.1 hb']
  exact mul_mul_mul_comm ..

/-- Restriction to a smaller annulus maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingRestrict_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) :
    intervalRingRestrict hpow hπ hc hr _ h₁
        (h₁₂.trans (≤q*((hr.trans_le h₁).trans_le h₁₂))) (mono h₂) b ∈
      frobeniusEigenspace hpow hπ hc (hr.trans_le h₁) h₁₂ a := by
  have h := congrArg (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) h₁ h₁₂ h₂)
    (mem_frobeniusEigenspace.1 hb)
  rw [intervalRingRestrict_intervalRingFrobenius, map_mul, AlgHom.map_algebraMap] at h
  rw [mem_frobeniusEigenspace]
  simpa only [intervalRingRestrict_intervalRingRestrict] using h

/-- A map of coefficient algebras maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingMap_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {A' : Type*} [CommRing A'] [Algebra O A']
    {F' : Type*} [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'}
    {hπ' : algebraMap O A' π = 0} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a) :
    intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg b ∈
      frobeniusEigenspace hpow' hπ' hc hr hrs a := by
  have h := congrArg (intervalRingMap hpow hπ hc hr (hr.trans_le hrs) hpow' hπ' g hg)
    (mem_frobeniusEigenspace.1 hb)
  rw [mem_frobeniusEigenspace, ← intervalRingMap_intervalRingRestrict,
    ← intervalRingMap_intervalRingRestrict, ← intervalRingMap_intervalRingFrobenius, h, map_mul,
    AlgHom.commutes]

/-- An eigenvector on the annulus with exponents in `[r, q r]` attains its norm on the boundary
circle with exponent `r`. -/
private theorem norm_boundaryRestrict_of_mem_frobeniusEigenspace {a : O} {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl a) :
    ‖boundaryRestrict hpow hπ hc hr b‖ = ‖b‖ := by
  rw [norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius b, eq_comm, max_eq_left]
  rw [mem_frobeniusEigenspace_iff_boundaryFrobenius_eq.1 hb]
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_algebraMap_intervalRing_le_one a))

/-- **An eigenvector of the Frobenius attains its norm on the inner boundary circle**, for every
eigenvalue `a : O`. -/
theorem norm_intervalRingRestrict_of_mem_frobeniusEigenspace {a : O}
    {b : B[hr, q*(hr.trans_le hrs)]} (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) :
    ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl
      (hrs.trans (≤q*(hr.trans_le hrs))) b‖ = ‖b‖ := by
  have hrqs := hrs.trans (≤q*(hr.trans_le hrs))
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  -- Bound the norm on the circle with exponent `ρ` by induction on `n` with `ρ ≤ q ^ n * r`.
  have key (n : ℕ) : ∀ (ρ : ℝ) (h₁ : r ≤ ρ) (h₂ : ρ ≤ q * s), ρ ≤ (q : ℝ) ^ n * r →
      ‖intervalRingRestrict hpow hπ hc hr _ h₁ le_rfl h₂ b‖ ≤
        ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl hrqs b‖ := by
    induction n with
    | zero =>
      intro ρ h₁ h₂ hρ
      obtain rfl : r = ρ := h₁.antisymm (by simpa using hρ)
      rfl
    | succ n ih =>
      intro ρ h₁ h₂ hρ
      obtain ⟨σ, rfl⟩ : ∃ σ, ρ = q * σ := ⟨ρ / q, by field_simp⟩
      have hσs : σ ≤ s := le_of_mul_le_mul_left h₂ (by positivity)
      rcases le_total r σ with hσ | hσ
      · -- The norm on the circle with exponent `q σ` is at most the norm for the exponent `σ`.
        have h := (norm_intervalRingRestrict_le (≤q*(hr.trans_le hσ)) le_rfl le_rfl _).trans_eq
          (norm_boundaryRestrict_of_mem_frobeniusEigenspace
            (intervalRingRestrict_mem_frobeniusEigenspace hb hσ le_rfl hσs)).symm
        simp only [boundaryRestrict_apply, intervalRingRestrict_intervalRingRestrict] at h
        exact h.trans (ih σ hσ _ (le_of_mul_le_mul_left (by rwa [← mul_assoc, ← pow_succ'])
          (by positivity)))
      · -- The circle lies in the annulus with exponents in `[r, q r]`.
        have h := (norm_intervalRingRestrict_le h₁ le_rfl (mono hσ) _).trans_eq
          (norm_boundaryRestrict_of_mem_frobeniusEigenspace
            (intervalRingRestrict_mem_frobeniusEigenspace hb le_rfl le_rfl hrs)).symm
        simpa only [boundaryRestrict_apply, intervalRingRestrict_intervalRingRestrict] using h
  obtain ⟨n, hn⟩ := exists_lt_pow_mul hq hr (q * s)
  rw [norm_eq_max_norm_intervalRingRestrict le_rfl hrqs hrqs le_rfl b, eq_comm]
  exact max_eq_left (key n _ hrqs le_rfl hn.le)

/-! ### Extension to larger annuli -/

/-- Enlarge the outer radius of an eigenvector from `q s` to `q s'` for `s ≤ s' ≤ q s`, by gluing it
with `φ⁻¹(a b)`. -/
private theorem exists_extend_right {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {s' : ℝ} (hss' : s ≤ s') (hs' : s' ≤ q * s) :
    ∃ b' ∈ frobeniusEigenspace hpow hπ hc hr (hrs.trans hss') a,
      intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans (≤q*(hr.trans_le hrs)))
        (mono hss') b' = b := by
  have hrs' := hrs.trans hss'
  let e := intervalRingFrobeniusEquiv hpow hπ hc hr (hr.trans_le hrs')
  let z := e.symm (algebraMap O _ a * intervalRingRestrict hpow hπ hc hr _ le_rfl hrs' hs' b)
  have hz : intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs') z =
      algebraMap O _ a * intervalRingRestrict hpow hπ hc hr _ le_rfl hrs' hs' b :=
    intervalRingFrobenius_intervalRingFrobeniusEquiv_symm _
  obtain ⟨b', ⟨hb', hz'⟩, -⟩ := existsUnique_intervalRingRestrict_eq (≤q*hr) (mono hrs) (mono hss')
    (y := b) (z := z) <|
      (intervalRingFrobeniusEquiv hpow hπ hc hr (hr.trans_le hrs)).injective <| by
      rw [intervalRingFrobeniusEquiv_apply, intervalRingFrobeniusEquiv_apply,
        ← intervalRingRestrict_intervalRingFrobenius le_rfl hrs hss', hz, map_mul,
        AlgHom.map_algebraMap, intervalRingRestrict_intervalRingRestrict,
        mem_frobeniusEigenspace.1 hb]
  refine ⟨b', mem_frobeniusEigenspace.2 ?_, hb'⟩
  rw [hz', hz, ← hb', intervalRingRestrict_intervalRingRestrict]

/-- Reduce the inner radius of an eigenvector from `r'` to `r` for `r ≤ r' ≤ q r`, by gluing it with
`a⁻¹ φ(b)`. -/
private theorem exists_extend_left {a : O} (ha : IsUnit (algebraMap O B[hr, hr.trans_le hrs] a))
    {r' : ℝ} (hrr' : r ≤ r') (hr' : r' ≤ q * r) (hrs' : r' ≤ s)
    {b : B[hr.trans_le hrr', q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc (hr.trans_le hrr') hrs' a) :
    ∃ b' ∈ frobeniusEigenspace hpow hπ hc hr hrs a,
      intervalRingRestrict hpow hπ hc hr _ hrr' (hrs'.trans (≤q*(hr.trans_le hrs))) le_rfl b' =
        b := by
  obtain ⟨y, hy⟩ := ha.dvd (a := intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
    (intervalRingRestrict hpow hπ hc _ _ hr' (mono hrs) le_rfl b))
  have ha' := ha.map (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) hrr' hrs' le_rfl)
  rw [AlgHom.map_algebraMap] at ha'
  obtain ⟨b', ⟨hy', hb'⟩, -⟩ := existsUnique_intervalRingRestrict_eq hrr' hrs'
    (≤q*(hr.trans_le hrs)) (y := y) (z := b) <| ha'.mul_left_cancel <| by
      rw [← mem_frobeniusEigenspace.1 hb,
        ← AlgHom.map_algebraMap (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) hrr' hrs'
          le_rfl), ← map_mul, ← hy, intervalRingRestrict_intervalRingFrobenius,
        intervalRingRestrict_intervalRingRestrict]
  refine ⟨b', mem_frobeniusEigenspace.2 ?_, hb'⟩
  rw [hy', ← hy, ← hb', intervalRingRestrict_intervalRingRestrict]

/-- Eigenvectors extend to annuli with a larger outer radius. -/
private theorem exists_extend_right_of_le_pow {a : O} (n : ℕ) {s' : ℝ} (hss' : s ≤ s')
    (hs' : s' ≤ (q : ℝ) ^ n * s) {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) :
    ∃ b' ∈ frobeniusEigenspace hpow hπ hc hr (hrs.trans hss') a,
      intervalRingRestrict hpow hπ hc hr _ le_rfl (hrs.trans (≤q*(hr.trans_le hrs)))
        (mono hss') b' = b := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = s' := hss'.antisymm (by simpa using hs')
    exact ⟨b, hb, by simp⟩
  | succ n ih =>
    have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 Nat.card_pos
    have hs := hr.trans_le hrs
    have h₁ : s ≤ min s' (q * s) := le_min hss' (≤q*hs)
    obtain ⟨b₁, hb₁, rfl⟩ := exists_extend_right hb h₁ (min_le_right _ _)
    obtain ⟨b₂, hb₂, rfl⟩ := ih (hrs := hrs.trans h₁) (min_le_left _ _) (by
      rw [mul_min_of_nonneg _ _ (by positivity), ← mul_assoc, ← pow_succ]
      exact le_min (le_mul_of_one_le_left (hs.le.trans hss') (one_le_pow₀ hq)) hs') hb₁
    exact ⟨b₂, hb₂, (intervalRingRestrict_intervalRingRestrict ..).symm⟩

/-- Eigenvectors for an invertible eigenvalue extend to annuli with a smaller inner radius. -/
private theorem exists_extend_left_of_le_pow {a : O}
    (ha : IsUnit (algebraMap O B[hr, hr.trans_le hrs] a)) (n : ℕ) {r' : ℝ} (hrr' : r ≤ r')
    (hr' : r' ≤ (q : ℝ) ^ n * r) (hrs' : r' ≤ s) {b : B[hr.trans_le hrr', q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc (hr.trans_le hrr') hrs' a) :
    ∃ b' ∈ frobeniusEigenspace hpow hπ hc hr hrs a,
      intervalRingRestrict hpow hπ hc hr _ hrr' (hrs'.trans (≤q*(hr.trans_le hrs))) le_rfl b' =
        b := by
  induction n generalizing r' with
  | zero =>
    obtain rfl : r = r' := hrr'.antisymm (by simpa using hr')
    exact ⟨b, hb, by simp⟩
  | succ n ih =>
    have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 Nat.card_pos
    have hq0 : (0 : ℝ) < q := one_pos.trans_le hq
    have h₁ : max r (r' / q) ≤ r' := max_le hrr' (div_le_self (hr.le.trans hrr') hq)
    have ha₁ := ha.map (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs)
      (le_max_left r (r' / q)) (h₁.trans hrs') le_rfl)
    rw [AlgHom.map_algebraMap] at ha₁
    obtain ⟨b₁, hb₁, rfl⟩ := exists_extend_left (hrs := h₁.trans hrs') ha₁ h₁
      ((div_le_iff₀' hq0).1 (le_max_right _ _)) hrs' hb
    obtain ⟨b₂, hb₂, rfl⟩ := ih (le_max_left _ _) (max_le
      (le_mul_of_one_le_left hr.le (one_le_pow₀ hq))
      ((div_le_iff₀' hq0).2 (by rwa [← mul_assoc, ← pow_succ']))) (h₁.trans hrs') hb₁
    exact ⟨b₂, hb₂, (intervalRingRestrict_intervalRingRestrict ..).symm⟩

/-- **Eigenvectors of the Frobenius extend uniquely to larger annuli.** For every `a : O`,
restriction from the eigenspace on the annulus with exponents in `[r, q s]` to the eigenspace on a
smaller annulus with exponents in `[r', q s']` is bijective. -/
theorem bijOn_intervalRingRestrict_frobeniusEigenspace (a : O) {r' s' : ℝ} (h₁ : r ≤ r')
    (h₁₂ : r' ≤ s') (h₂ : s' ≤ s) :
    Set.BijOn (intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) h₁
        (h₁₂.trans (≤q*((hr.trans_le h₁).trans_le h₁₂))) (mono h₂))
      (frobeniusEigenspace hpow hπ hc hr hrs a)
      (frobeniusEigenspace hpow hπ hc (hr.trans_le h₁) h₁₂ a) := by
  refine ⟨fun b hb ↦ intervalRingRestrict_mem_frobeniusEigenspace hb h₁ h₁₂ h₂,
    (intervalRingRestrict_injective ..).injOn, fun b hb ↦ ?_⟩
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hr' := hr.trans_le h₁
  have hs' := hr'.trans_le h₁₂
  rcases algebraMap_intervalRing_eq_zero_or_isUnit (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hs := hr.trans_le hrs) a with ha | ha
  · -- The eigenspace for the eigenvalue zero vanishes.
    refine ⟨0, zero_mem _, ?_⟩
    have ha' := congrArg (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) h₁ h₁₂ h₂) ha
    rw [AlgHom.map_algebraMap, map_zero] at ha'
    have hb' := mem_frobeniusEigenspace.1 hb
    rw [ha', zero_mul, ← intervalRingFrobeniusEquiv_apply, EmbeddingLike.map_eq_zero_iff] at hb'
    rw [map_zero, intervalRingRestrict_injective _ _ _ (hb'.trans (map_zero _).symm)]
  · obtain ⟨n, hn⟩ := exists_lt_pow_mul hq hs' s
    obtain ⟨m, hm⟩ := exists_lt_pow_mul hq hr r'
    obtain ⟨b₁, hb₁, rfl⟩ := exists_extend_right_of_le_pow n h₂ hn.le hb
    obtain ⟨b₂, hb₂, rfl⟩ := exists_extend_left_of_le_pow (hrs := hrs) ha m h₁ hm.le
      (h₁₂.trans h₂) hb₁
    exact ⟨b₂, hb₂, (intervalRingRestrict_intervalRingRestrict ..).symm⟩

/-- **Bounded eigenvectors of the Frobenius for eigenvalues in the maximal ideal vanish.** Let `a`
be in the maximal ideal of `O`, for example `a = π`. Let `b_[r,s]` be a family of functions on the
annuli with exponents in `[r, s]`, for all `r, s > 0`, such that `φ(b_[q r,q s]) = a b_[r,s]`. If
the norms of all `b_[r,s]` have a common bound, then the functions are zero. -/
theorem eq_zero_of_forall_norm_le_of_intervalRingFrobenius_eq {a : O} (ha : a ∈ maximalIdeal O)
    {b : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s), B[hr, hs]} {C : ℝ}
    (hle : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s), ‖b hr hs‖ ≤ C)
    (hφ : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s),
      intervalRingFrobenius hpow hπ hc hr hs (b (q*hr) (q*hs)) = algebraMap O _ a * b hr hs)
    (hr : 0 < r) (hs : 0 < s) : b hr hs = 0 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  -- As `φ` is isometric, the norm of `b_[q r,q s]` is at most `c` times that of `b_[r,s]`.
  refine eq_zero_of_forall_exists_norm_le_mul hc.2
    (d := fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} ↦ b p.property.1 p.property.2)
    (fun p ↦ hle _ _) (fun ⟨⟨r, s⟩, hr, hs⟩ ↦ ?_) ⟨(r, s), hr, hs⟩
  obtain ⟨r, rfl⟩ : ∃ r', q * r' = r := ⟨r / q, mul_div_cancel₀ r hq.ne'⟩
  obtain ⟨s, rfl⟩ : ∃ s', q * s' = s := ⟨s / q, mul_div_cancel₀ s hq.ne'⟩
  have hr' := pos_of_mul_pos_right hr hq.le
  have hs' := pos_of_mul_pos_right hs hq.le
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1
    ((Fact.out : maximalIdeal O = Ideal.span {π}) ▸ ha)
  refine ⟨⟨(r, s), hr', hs'⟩, ?_⟩
  rw [← norm_intervalRingFrobenius (hr := hr') (hs := hs'), hφ, map_mul, mul_assoc,
    norm_algebraMap_self_mul_intervalRing]
  exact mul_le_mul_of_nonneg_left (norm_mul_le_of_norm_le_one_left
    (norm_algebraMap_intervalRing_le_one a) _) hc.1.le

end TauCeti.RamifiedWittVector
