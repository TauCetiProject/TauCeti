/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
public import TauCeti.RingTheory.Perfectoid.Chart.Local

import Mathlib.RingTheory.WittVector.Domain
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.WittVector.Complete

/-!
# Topological bases and coordinates of `A_inf` over the ring of a chart

For a chart `c : TauCeti.Perfectoid.Chart p A f` in `A_inf = W(A♭)` with `A♭ = PreTilt A p` a
domain, `c.S` is complete local with maximal ideal `𝔪 = (p, z)` (`Chart/Local.lean`). This file
proves `A_inf` is `𝔪`-adically separated (`isHausdorff_maximalIdeal_S`), constructs an `𝔪`-adic
topological basis `c.adicBasis` of `A_inf` over `c.S` containing `1` together with its coordinate
retraction `c.coord₀` whenever `c.uniformizer ≠ 0`, deduces `dvd_iff_coe_dvd`, and proves
`p_dvd_of_forall_constantCoeff_coord_eq_zero`.

Mathematically, `c.coord₀` exhibits `c.S` as a `c.S`-direct summand of `A_inf`, allowing
`c.S`-linear maps to be extended to `A_inf` and enabling
`p`-divisibility in `A_inf` to be detected through basis coordinates.

## Provenance

Adapted from `New.Lift.Chart.exists_adicBasis_coord_eq_self`, `adicBasis`, `oneIndex`, `coord₀`,
`coord₀_coe`, and `dvd_iff_coe_dvd` (`src/Lib/PadicHodge/Kisin/Charts.lean`) and
`New.Lift.Chart.p_dvd_of_forall_coord_eq_zero` (`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean`)
of `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `O_C` to a `p`-adically complete ring `A` with `¬IsUnit (p : A)` and
`IsDomain (PreTilt A p)`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
-/

public section

noncomputable section

open Ideal IsLocalRing _root_.WittVector

namespace TauCeti.Perfectoid.Chart

universe u

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- The image of the chart generator `⟨c.z, c.z_mem_S⟩ : c.S` in `A_inf = W(A♭)` is the
Teichmüller lift `[c.uniformizer]`. -/
@[simp]
theorem algebraMap_z_S :
    algebraMap c.S (WittVector p (PreTilt A p)) ⟨c.z, c.z_mem_S⟩ = teichmuller p c.uniformizer := by
  simp [Algebra.algebraMap_eq_smul_one, Subring.smul_def, c.z_def]

variable [IsDomain (PreTilt A p)]

/-- The maximal ideal of `c.S` maps to `Ideal.span {p, [c.uniformizer]}` in `A_inf = W(A♭)`. -/
theorem map_maximalIdeal_S :
    (maximalIdeal c.S).map (algebraMap c.S (WittVector p (PreTilt A p))) =
      Ideal.span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} := by
  rw [c.maximalIdeal_S, Ideal.map_span, Set.image_pair, map_natCast, c.algebraMap_z_S]

/-- `A_inf = W(A♭)` is separated for the maximal ideal `(p, z)` of the chart ring `c.S`. -/
instance isHausdorff_maximalIdeal_S :
    IsHausdorff (maximalIdeal c.S) (WittVector p (PreTilt A p)) := by
  refine (IsHausdorff.map_algebraMap_iff (S := WittVector p (PreTilt A p))).mp ?_
  rw [c.map_maximalIdeal_S]
  exact WittVector.isHausdorff_span_p_teichmuller (p := p) c.uniformizer

/-- When `c.uniformizer ≠ 0`, `z` is regular on `A_inf / p A_inf`. -/
theorem isSMulRegular_quotSMulTop_z (hϖ : c.uniformizer ≠ 0) :
    IsSMulRegular (QuotSMulTop (p : c.S) (WittVector p (PreTilt A p)))
      (⟨c.z, c.z_mem_S⟩ : c.S) := by
  refine TauCeti.isSMulRegular_quotSMulTop_iff.2 fun m w hw ↦ ?_
  have hcoeff : c.uniformizer * m.coeff 0 = 0 := by
    simpa [c.z_def, Subring.smul_def, map_mul, map_natCast, CharP.cast_eq_zero] using
      congrArg (WittVector.constantCoeff (p := p)) hw.symm
  have hm0 : m.coeff 0 = 0 := (mul_eq_zero.mp hcoeff).resolve_left hϖ
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (by rwa [← WittVector.ker_constantCoeff, RingHom.mem_ker] :
      m ∈ Ideal.span {(p : WittVector p (PreTilt A p))})
  exact ⟨q, Submodule.mem_top, by simpa [Subring.smul_def] using hq.symm⟩

/-- **Existence of a `(p, z)`-adic topological basis of `A_inf` over `c.S` containing `1`.**
When `c.uniformizer ≠ 0` (in particular whenever `(p : A) ≠ 0`), `A_inf` admits a `(p, z)`-adic
topological basis `d` over `c.S` with a distinguished index `i` such that `d.b i = 1` and
`d.coord i` restricts to the identity on `c.S`. -/
theorem exists_adicBasis_coord_eq_self (hϖ : c.uniformizer ≠ 0) :
    ∃ (ι : Type u) (d : AdicBasis ι (maximalIdeal c.S) (WittVector p (PreTilt A p))) (i : ι),
      d.b i = 1 ∧ ∀ s : c.S, d.coord i s = s := by
  have : IsAdicComplete (maximalIdeal c.S) c.S := c.maximalIdeal_S ▸ c.isAdicComplete_S
  have hp_ne := WittVector.p_ne_zero p (PreTilt A p)
  have hp_reg : IsSMulRegular (WittVector p (PreTilt A p)) (p : c.S) := fun a b hab ↦
    mul_left_cancel₀ hp_ne (by simpa [Subring.smul_def] using hab)
  have hindep : LinearIndepOn (c.S ⧸ maximalIdeal c.S)
      (maximalIdeal c.S • ⊤ : Submodule c.S (WittVector p (PreTilt A p))).mkQ {1} := by
    let : Field (c.S ⧸ maximalIdeal c.S) := Ideal.Quotient.field (maximalIdeal c.S)
    have hone : (1 : WittVector p (PreTilt A p)) ∉
        (maximalIdeal c.S • ⊤ : Submodule c.S (WittVector p (PreTilt A p))) := fun hmem ↦ by
      have h1 : (1 : WittVector p (PreTilt A p)) ∈
          Ideal.span {(p : WittVector p (PreTilt A p)), teichmuller p c.uniformizer} := by
        simpa [Ideal.smul_top_eq_map, c.map_maximalIdeal_S] using hmem
      exact c.not_isUnit_uniformizer
        (WittVector.span_p_teichmuller_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1))
    rw [linearIndepOn_iff_notMem_span]
    exact fun x hx ↦ by
      simpa [Set.mem_singleton_iff.mp hx, Submodule.Quotient.mk_eq_zero] using hone
  obtain ⟨ι, d, h1⟩ := TauCeti.exists_adicBasis c.maximalIdeal_S (.inr hp_reg)
    (c.isSMulRegular_quotSMulTop_z hϖ) {1} hindep
  obtain ⟨i, hi⟩ := h1 (Set.mem_singleton 1)
  refine ⟨ι, d, i, hi, fun s ↦ ?_⟩
  have hcomb : Finsupp.linearCombination c.S d.b (Finsupp.single i s) =
      (s : WittVector p (PreTilt A p)) := by simp [hi, Subring.smul_def]
  rw [← hcomb, d.dual i (Finsupp.single i s), Finsupp.single_eq_same]

/-- The index type of `c.adicBasis`. -/
def adicBasisIndex (hϖ : c.uniformizer ≠ 0) : Type u :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose

/-- A chosen `(p, z)`-adic topological basis of `A_inf` over `c.S` containing `1`. -/
def adicBasis (hϖ : c.uniformizer ≠ 0) :
    AdicBasis (c.adicBasisIndex hϖ) (maximalIdeal c.S) (WittVector p (PreTilt A p)) :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose

/-- The distinguished index of `1` in `c.adicBasis`. -/
def oneIndex (hϖ : c.uniformizer ≠ 0) : c.adicBasisIndex hϖ :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose

/-- The basis element of `c.adicBasis` at `c.oneIndex` is `1`. -/
@[simp]
theorem adicBasis_b_oneIndex (hϖ : c.uniformizer ≠ 0) :
    (c.adicBasis hϖ).b (c.oneIndex hϖ) = 1 :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose_spec.1

/-- The `c.S`-linear coordinate retraction `A_inf →ₗ[c.S] c.S` of `c.adicBasis` at `c.oneIndex`. -/
def coord₀ (hϖ : c.uniformizer ≠ 0) : WittVector p (PreTilt A p) →ₗ[c.S] c.S :=
  (c.adicBasis hϖ).coord (c.oneIndex hϖ)

/-- Unfolding lemma identifying `c.coord₀` with the `c.oneIndex`-coordinate of `c.adicBasis`. -/
theorem coord₀_def (hϖ : c.uniformizer ≠ 0) :
    c.coord₀ hϖ = (c.adicBasis hϖ).coord (c.oneIndex hϖ) := by
  rfl

/-- The coordinate retraction `c.coord₀` is the identity on `c.S`. -/
@[simp]
theorem coord₀_coe (hϖ : c.uniformizer ≠ 0) (s : c.S) : c.coord₀ hϖ s = s :=
  (c.exists_adicBasis_coord_eq_self hϖ).choose_spec.choose_spec.choose_spec.2 s

/-- **Divisibility in `c.S` is detected in `A_inf`.** Since `c.S` is a direct summand of `A_inf`
via `c.coord₀`, `a ∣ b` in `c.S` iff `(a : A_inf) ∣ (b : A_inf)`. -/
theorem dvd_iff_coe_dvd (hϖ : c.uniformizer ≠ 0) {a b : c.S} :
    a ∣ b ↔ (a : WittVector p (PreTilt A p)) ∣ (b : WittVector p (PreTilt A p)) := by
  refine ⟨map_dvd c.S.subtype, fun ⟨x, hx⟩ ↦ ⟨c.coord₀ hϖ x, ?_⟩⟩
  rw [← c.coord₀_coe hϖ b, hx]
  simpa [Subring.smul_def, smul_eq_mul] using map_smul (c.coord₀ hϖ) a x

/-- If every coordinate of `a ∈ A_inf` with respect to a `(p, z)`-adic topological basis over `c.S`
has zero constant Witt coefficient (i.e. vanishes modulo `p`), then `p ∣ a` in `A_inf`. -/
theorem p_dvd_of_forall_constantCoeff_coord_eq_zero {ι : Type*}
    (d : AdicBasis ι (maximalIdeal c.S) (WittVector p (PreTilt A p)))
    {a : WittVector p (PreTilt A p)}
    (ha : ∀ i : ι, WittVector.constantCoeff (d.coord i a : WittVector p (PreTilt A p)) = 0) :
    (p : WittVector p (PreTilt A p)) ∣ a := by
  rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
  refine c.isAdicComplete_span_uniformizer.toIsHausdorff.haus' _ fun n ↦ SModEq.zero.mpr ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let K : Submodule c.S (WittVector p (PreTilt A p)) :=
    ((Ideal.span {c.uniformizer} ^ n : Ideal (PreTilt A p)).comap
      (WittVector.constantCoeff (p := p))).restrictScalars c.S
  have hle : maximalIdeal c.S ^ n • (⊤ : Submodule c.S (WittVector p (PreTilt A p))) ≤ K := by
    intro x hx
    have hmap : ((maximalIdeal c.S ^ n).map (algebraMap c.S (WittVector p (PreTilt A p)))).map
        (WittVector.constantCoeff (p := p)) ≤ Ideal.span {c.uniformizer} ^ n := by
      rw [Ideal.map_pow, Ideal.map_pow, c.map_maximalIdeal_S, Ideal.map_span, Set.image_pair,
        map_natCast]
      simp [CharP.cast_eq_zero]
    exact hmap (Ideal.mem_map_of_mem _ (by simpa [Ideal.smul_top_eq_map] using hx))
  exact d.mem_of_coord hle fun i ↦ by
    simp only [K, Submodule.restrictScalars_mem, Ideal.mem_comap, Subring.smul_def, smul_eq_mul,
      map_mul, ha i, zero_mul, zero_mem]

end TauCeti.Perfectoid.Chart

end
