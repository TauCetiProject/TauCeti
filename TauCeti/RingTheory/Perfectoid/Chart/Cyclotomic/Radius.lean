/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.CongruenceSpan
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.Chart.Cyclotomic.BMaxPlus

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Divisibility.PowCancel
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Jacobson.FrobeniusFactorization
import TauCeti.RingTheory.Perfectoid.AMax.Divisibility
import TauCeti.RingTheory.Perfectoid.AMax.Frobenius.Twist
import TauCeti.RingTheory.Perfectoid.AMax.Reduction
import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Specialization.Kernel
import TauCeti.RingTheory.Perfectoid.FontaineTheta
import TauCeti.RingTheory.PowerSeries.Adic.Hom
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Matrix.CongruenceSpan
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Units

/-!
# The radius lemma

Let `C` be a complete perfectoid field, `c` a chart over `𝒪[C]` with `S ⊆ A_inf`, ring
`S_B ⊆ B⁺_max` (`TauCeti.Perfectoid.Chart.SB`), uniformizer `z` and Eisenstein element `E`, and let
`ε ∈ 𝒪[C]♭` with `(ε ^ (1 / p))♯` a primitive `p`-th root of unity, `μ = [ε] - 1`. Let `σ` be a
ring endomorphism of `B⁺_max` commuting with the Frobenius `φ` and extending the map of `A_inf`
induced by a ring endomorphism `τ₀` of `𝒪[C]` that fixes the constants of the chart and has
`τ₀(z) = [ε] z`; for instance, the action of a Galois element fixing the chart.

The radius lemma says: if `Z` over `S_B` has `Z' Z = E ^ h` for some `Z'` over `B⁺_max` and
`σ Z = Z G` for some `G` over `A_inf`, and `3 e ≤ p ^ l`, then for every `b` we can write
`φ ^ l (Z) = φ ^ l (E) ^ b C V` with `C` fixed by every ring endomorphism fixing the constants of
the chart and `V` invertible over `A_max`, such that for `e N ≤ p ^ l δ` the vectors `y ∈ S ^ d`
with `V y` natural modulo `E ^ N` span a submodule containing `p ^ (4 δ) S ^ d`.

The proof first multiplies `Z` by a matrix `B` whose entries are constants of the chart divided
by powers of `p`, so that `B Z = 1 + z R` with `R` over `S_B` (using the decomposition
`TauCeti.Perfectoid.Chart.eventually_exists_natCast_pow_mul_eq_add_z_mul` of `S_B`). As `σ` moves
`S_B` by multiples of `z φ⁻¹(μ)`, the relation `σ (B Z) = B Z G` lets one divide by
`φ⁻¹(μ) z ^ (n + 1)` again and again, at the cost of a factor `p ^ (v_p(n + 1) + 1)` each time
(lifting the exponent for `[ε] ^ (n + 1) - 1`). Since `z ^ (p ^ l) = p ^ 3 T` in `A_max`, these
successive approximations converge, and `p ^ 2 φ ^ l (R_ij)` is the value of a power series at
`X = z ^ (p ^ l) / p ^ 2 = p T`. This makes `φ ^ l (B Z)` the value of a matrix `1 + X F`, which is
invertible over `S⟦X⟧`; its value gives `V`, and the congruence statement follows from
`AlgHom.pow_nsmul_mem_span_natCongruentSet_of_eval`.

## Main definitions

* `TauCeti.Perfectoid.Chart.IsRadiusFactorization c ε Z l b V C`: `φ ^ l (Z) = φ ^ l (E) ^ b C V`
  with `C` fixed by the ring endomorphisms fixing the constants of the chart, and `V` integral in
  the sense of the congruence spans above.

## Main results

* `TauCeti.Perfectoid.Chart.exists_isRadiusFactorization`: the radius lemma.

## References

* M. Kisin, *Crystalline representations and F-crystals* (2006), Lemma 1.2.6.
* M. Kisin, *Potentially semi-stable deformation rings*, J. Amer. Math. Soc. 21 (2008), Lemma 2.2.
* B. Bhatt, P. Scholze, *Prismatic F-crystals and crystalline Galois representations* (2023),
  proof of Theorem 5.6.

## Provenance

Adapted from `New.Lift.Chart.radius_lemma`, `New.Lift.Chart.IsRadiusFactorization`,
`New.Lift.Chart.exists_ev_eq_frobEnd_pow`,
`New.Lift.Chart.exists_ainfToBPlus_eq_p_pow_mul_sub_z_mul`,
`New.Lift.Chart.exists_mul_eq_one_add_z_smul` and
`New.Lift.Chart.tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul` in `src/Lib/PadicHodge/RadiusLemma.lean` of
the community GRH project (https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated for ring endomorphisms instead
of the Galois action.
-/

public section

open _root_.WittVector PowerSeries
open scoped NormedField Valued

namespace TauCeti.Perfectoid.Chart

section General

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ}

/-- `IsRadiusFactorization c ε Z l b V C` says that, after `l` Frobenius steps, the matrix `Z`
over `B⁺_max` factors as `φ ^ l (E) ^ b • (C * V)`, where `C` is fixed by every ring endomorphism
of `B⁺_max` that fixes the Witt vectors of the constants of the chart, and `V` is invertible over
`A_max` and integral in the following sense: whenever `e N ≤ p ^ l δ`, the vectors `y ∈ S ^ d` for
which `V y` is congruent modulo `E ^ N` to a vector of natural numbers span a submodule containing
`p ^ (4 δ) S ^ d`. -/
structure IsRadiusFactorization (c : Chart p A f) (ε : PreTilt A p) {d : Type*} [Fintype d]
    [DecidableEq d]
    (Z : Matrix d d (BMaxPlus p ε)) (l b : ℕ) (V : (Matrix d d (AMax p ε))ˣ)
    (C : Matrix d d (BMaxPlus p ε)) : Prop where
  /-- Every ring endomorphism of `B⁺_max` that fixes the constants of the chart fixes `C`. -/
  map_eq : ∀ σ : BMaxPlus p ε →+* BMaxPlus p ε,
    (∀ w, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
      (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) →
    C.map σ = C
  /-- After `l` Frobenius steps, `Z` is `φ ^ l (E) ^ b • (C * V)`. -/
  map_frobenius_iterate : Z.map (BMaxPlus.frobenius p ε)^[l] =
    (BMaxPlus.frobenius p ε)^[l] (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E) ^ b •
      (C * V.val.map (algebraMap (AMax p ε) (BMaxPlus p ε)))
  /-- For `e N ≤ p ^ l δ`, the `y` with `V y` natural modulo `E ^ N` span at least
  `p ^ (4 δ) S ^ d`. -/
  pow_nsmul_mem_span : ∀ N δ : ℕ, c.e * N ≤ p ^ l * δ → ∀ x : d → c.S,
    p ^ (4 * δ) • x ∈ Submodule.span c.S (Matrix.natCongruentSet c.S
      (V.val.map (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Ideal.span {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E ^ N}))

/-- The Frobenius of `B⁺_max` restricts on `S` to the Frobenius of the chart. -/
private theorem iterate_frobenius_algebraMap_S (c : Chart p A f) (ε : PreTilt A p) (l : ℕ)
    (s : c.S) :
    (BMaxPlus.frobenius p ε)^[l] (algebraMap c.S (BMaxPlus p ε) s) =
      algebraMap c.S (BMaxPlus p ε) (c.frobenius^[l] s) := by
  rw [algebraMap_S_eq, algebraMap_S_eq, BMaxPlus.iterate_frobenius_algebraMap_wittVector,
    c.coe_frobenius_iterate_apply]
  rfl

/-- If `z ^ (p ^ l) = p ^ 2 ev X`, then `φ ^ l (E)` is `p` times the value of a unit of `S⟦X⟧`,
as `E = p + z r`. -/
private theorem exists_iterate_frobenius_E_eq (c : Chart p A f) (ε : PreTilt A p) {l : ℕ}
    {ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε}
    (hX : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ^ p ^ l = p ^ 2 * ev X) :
    ∃ e : (c.S⟦X⟧)ˣ, (BMaxPlus.frobenius p ε)^[l]
      (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E) = p * ev e := by
  obtain ⟨r, hr⟩ := c.z_dvd_frobE_sub_p 0
  rw [c.frobE_zero] at hr
  have hu : IsUnit (1 + X * PowerSeries.C (p * c.frobenius^[l] r)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine ⟨hu.unit, ?_⟩
  have hE : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E =
      algebraMap c.S (BMaxPlus p ε) ⟨c.E, c.E_mem_S⟩ :=
    (c.algebraMap_S_eq ε ⟨c.E, c.E_mem_S⟩).symm
  rw [hE, eq_add_of_sub_eq' hr, c.iterate_frobenius_algebraMap_S, iterate_map_add,
    iterate_map_mul, Function.iterate_fixed (map_natCast _ p), c.frobenius_iterate_z, map_add,
    map_mul, map_pow, map_natCast, IsUnit.unit_spec, map_add, map_one, map_mul, C_eq_algebraMap,
    AlgHom.commutes, map_mul, map_natCast, algebraMap_S_eq, hX]
  ring

omit [IsAdicComplete (Ideal.span {(p : A)}) A] in
/-- Let `p ^ m y` be the image in `B⁺_max` of the Witt vector of a constant of the chart. Then every
ring endomorphism of `B⁺_max` fixing these images fixes each `φ ^ k (y)`. -/
private theorem map_iterate_frobenius_eq_of_natCast_pow_mul_eq {ε : PreTilt A p}
    {y : BMaxPlus p ε} {m : ℕ} {w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)}
    (hy : (p : BMaxPlus p ε) ^ m * y = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
      (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w))
    {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hσ : ∀ w, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
      (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) (k : ℕ) :
    σ ((BMaxPlus.frobenius p ε)^[k] y) = (BMaxPlus.frobenius p ε)^[k] y := by
  have hsc : Function.Semiconj (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype)
      WittVector.frobenius (WittVector.frobeniusEquiv p (PreTilt A p)) := fun w ↦ by
    rw [WittVector.frobeniusEquiv_apply, WittVector.map_frobenius]
  have hk : (p : BMaxPlus p ε) ^ m * (BMaxPlus.frobenius p ε)^[k] y =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
        (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
          (WittVector.frobenius^[k] w)) := by
    rw [← Function.iterate_fixed (map_natCast (BMaxPlus.frobenius p ε) p) k, ← iterate_map_pow,
      ← iterate_map_mul, hy, BMaxPlus.iterate_frobenius_algebraMap_wittVector,
      (hsc.iterate_right k w)]
  refine ((BMaxPlus.isUnit_natCast p ε).pow m).mul_left_cancel ?_
  rw [hk, ← hσ, ← hk, map_mul, map_pow, map_natCast]

/-- If `B Z = 1 + z R` and `ev₀ : S⟦X⟧ → A_max` sends `X` to `z ^ (p ^ l) / p ^ 2`, with
`ev₀ F_ij = p ^ 2 φ ^ l (R_ij)`, then `φ ^ l (B) φ ^ l (Z) = ev₀ (1 + X F)`. -/
private theorem map_iterate_frobenius_mul_eq (c : Chart p A f) {ε : PreTilt A p} {d : Type*}
    [Fintype d] [DecidableEq d] {l : ℕ} {ev₀ : c.S⟦X⟧ →ₐ[c.S] AMax p ε}
    (hX : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ^ p ^ l =
      p ^ 2 * algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ X))
    {B Z R : Matrix d d (BMaxPlus p ε)}
    (hBZ : B * Z = 1 + algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z • R)
    {F : d → d → c.S⟦X⟧}
    (hF : ∀ i j, algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ (F i j)) =
      p ^ 2 * (BMaxPlus.frobenius p ε)^[l] (R i j)) :
    B.map (BMaxPlus.frobenius p ε)^[l] * Z.map (BMaxPlus.frobenius p ε)^[l] =
      ((1 + (X : c.S⟦X⟧) • Matrix.of F).map ev₀).map (algebraMap (AMax p ε) (BMaxPlus p ε)) := by
  set Φ := BMaxPlus.frobenius p ε ^ l
  have hΦ : ⇑Φ = (BMaxPlus.frobenius p ε)^[l] := RingHom.coe_pow _ _
  have hΦz : Φ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ^ p ^ l := by
    have h := c.iterate_frobenius_algebraMap_S ε l ⟨c.z, c.z_mem_S⟩
    rwa [c.frobenius_iterate_z, map_pow, algebraMap_S_eq, ← hΦ] at h
  rw [← hΦ] at hF ⊢
  rw [← Matrix.map_mul, hBZ, Matrix.map_map]
  ext i j
  have h1 : Φ ((1 : Matrix d d (BMaxPlus p ε)) i j) =
      algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ ((1 : Matrix d d c.S⟦X⟧) i j)) := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Function.comp_apply, map_add, map_mul, h1, hΦz, hX, hF]
  ring

end General

section PerfectoidField

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]
  {f : ℕ} (c : Chart p 𝒪[C] f) {ε : PreTilt (𝒪[C]) p}
  (hε : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)

local notation "W" => WittVector p (PreTilt (𝒪[C]) p)
local notation "ι" => algebraMap (WittVector p (PreTilt (𝒪[C]) p)) (BMaxPlus p ε)
local notation "τ" => RingEquiv.symm (frobeniusEquiv p (PreTilt (𝒪[C]) p)) (mu p ε)

include hε in
/-- **Descent of divisibility by `φ⁻¹(μ)`.** If `φ⁻¹(μ)` divides `E ^ k a` in `B⁺_max`, for
`a ∈ A_inf`, then it divides `a` in `A_inf`. -/
private theorem frobeniusEquiv_symm_mu_dvd_of_algebraMap_dvd {k : ℕ} {a : W}
    (h : ι τ ∣ ι (c.E ^ k * a)) : τ ∣ a := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hε1 := PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε
  have := hε.neZero'
  have hp : (p : 𝒪[C]) ≠ 0 := NeZero.ne _
  -- `θ ∘ φ ^ (j + 1)` kills the multiples of `φ⁻¹(μ)`, and does not kill `p` and `E`
  have htheta {a : W} (h : τ ∣ a) (j : ℕ) :
      fontaineTheta (𝒪[C]) p ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1] a) = 0 := by
    obtain ⟨b, rfl⟩ := h
    rw [iterate_map_mul, Function.iterate_succ_apply, RingEquiv.apply_symm_apply, map_mul,
      PreTilt.fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε hε1 j, zero_mul]
  refine BMaxPlus.dvd_of_algebraMap_dvd_pow_mul p ε hξ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (b := 1) (by rw [mul_one]; exact frobeniusEquiv_symm_mu_dvd_xi_sub_natCast p ε) h
  · refine PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero ε hε
      fun j ↦ ?_
    have := htheta hx j
    rwa [iterate_map_mul, Function.iterate_fixed (map_natCast _ p), map_mul, map_natCast,
      mul_eq_zero, or_iff_right hp] at this
  · refine PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero ε hε
      fun j ↦ ?_
    have := htheta hx j
    obtain ⟨u, hu⟩ := c.associated_E_xi ε hε
    have hE : fontaineTheta (𝒪[C]) p ((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1] c.E) ≠ 0 :=
      fun h0 ↦ hp <| by
        rw [← PreTilt.fontaineTheta_iterate_frobeniusEquiv_succ_xi ε hε1 j, ← hu, iterate_map_mul,
          map_mul, h0, zero_mul]
    rwa [iterate_map_mul, map_mul, mul_eq_zero, or_iff_right hE] at this

include hε in
/-- The image of `z` in `B⁺_max` is a nonzerodivisor, as `θ (z)` is a unit of `𝒪[C][1/p]`. -/
private theorem algebraMap_z_mem_nonZeroDivisors : ι c.z ∈ nonZeroDivisors (BMaxPlus p ε) := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hθ := PreTilt.fontaineTheta_xi_eq_zero ε hε
  have hker : RingHom.ker (fontaineTheta (𝒪[C]) p) = Ideal.span {xi p ε} := by
    obtain ⟨u, hu⟩ := c.associated_E_xi ε hε
    rw [c.ker_fontaineTheta_eq_span_E, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]
  refine BMaxPlus.mem_nonZeroDivisors_of_theta_mem_nonZeroDivisors p ε hξ hθ hker ?_
  rw [BMaxPlus.theta_algebraMap_wittVector]
  exact (c.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z 0).mem_nonZeroDivisors

include hε in
/-- **Descent of divisibility by `φ⁻¹(μ) z ^ n`.** If `φ⁻¹(μ) z ^ n` divides `E ^ k a` in
`B⁺_max`, for `a ∈ A_inf`, then it divides `a` in `A_inf`. -/
private theorem frobeniusEquiv_symm_mu_mul_z_pow_dvd_of_algebraMap_dvd {n k : ℕ} {a : W}
    (h : ι (τ * c.z ^ n) ∣ ι (c.E ^ k * a)) : τ * c.z ^ n ∣ a := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  obtain ⟨b, rfl⟩ := c.frobeniusEquiv_symm_mu_dvd_of_algebraMap_dvd hε
    ((map_dvd ι (dvd_mul_right _ _)).trans h)
  refine mul_dvd_mul_left _ ((ι : W →+* BMaxPlus p ε).toMonoidHom.pow_dvd_of_map_dvd_pow_mul
    (E := c.E) (isRegular_iff_mem_nonZeroDivisors.mpr
      (c.algebraMap_z_mem_nonZeroDivisors hε)).left
    (fun h' ↦ c.z_dvd_of_algebraMap_dvd_E_pow_mul hξ (c.associated_E_xi ε hε).dvd h') (k := k) ?_)
  -- cancel `φ⁻¹(μ)`, a nonzerodivisor of `B⁺_max`
  obtain ⟨d, hd⟩ := h
  refine ⟨d, (isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)).left ?_⟩
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_pow] at hd ⊢
  linear_combination hd

include hε in
/-- `p ^ n` divides `z ^ N` in `A_max` when `e n ≤ N`, since `z ^ e ∈ (p, E) = (p, ξ)` and `p`
divides `ξ` in `A_max`. -/
private theorem exists_algebraMap_z_pow_eq {n N : ℕ} (h : c.e * n ≤ N) :
    ∃ y : AMax p ε, algebraMap W (AMax p ε) (c.z ^ N) = (p : AMax p ε) ^ n * y := by
  obtain ⟨u, hu⟩ := c.associated_E_xi ε hε
  have hmem : c.z ^ c.e ∈ Ideal.span {(p : W), xi p ε} := by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp c.z_pow_mem_span_E_p
    exact Ideal.mem_span_pair.mpr ⟨b, a * ↑u⁻¹, by
      linear_combination hab - a * ↑u⁻¹ * hu + a * c.E * u.inv_mul⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have hN : c.z ^ (c.e * n + m) ∈ Ideal.span {(p : W), xi p ε} ^ n := by
    rw [pow_add, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem n)
  exact AMax.natCast_pow_dvd_algebraMap_of_mem_span_pow p ε hN

include hε in
/-- **Lifting the exponent for a chart.** For `n ≠ 0` there are `α, β ∈ A_inf` with
`φ⁻¹(μ) E (p ^ v_p(n) + β z) = α ([ε] ^ n - 1)`. -/
private theorem exists_mul_eq_mul_teichmuller_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : W, τ * c.E * ((p : W) ^ padicValNat p n + β * c.z) =
      α * (teichmuller p ε ^ n - 1) := by
  have hε1 := PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε
  refine RingHom.exists_mul_pow_add_mul_eq_mul_pow_sub_one
    (WittVector.frobenius (p := p) (R := PreTilt (𝒪[C]) p))
    (frobenius_teichmuller _) ?_ ?_ ?_ ?_ fun b _ ↦ ?_
  · rw [← WittVector.frobeniusEquiv_apply, RingEquiv.apply_symm_apply, mu_eq]
  · rw [← mu_eq, mul_comm]
    exact (c.associated_E_mul_frobeniusEquiv_symm_mu ε hε).symm
  · -- `[ε] ^ p ^ v - 1` lies in the kernel of `θ`, so its zeroth coordinate is in the Jacobson
    -- radical of `𝒪[C]♭`
    have h0 := WittVector.coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta
      (ξ := teichmuller p ε ^ p ^ padicValNat p n - 1) (RingHom.mem_ker.mpr (by
        rw [map_sub, map_pow, fontaineTheta_teichmuller, hε1, one_pow, map_one, sub_self]))
    refine Ring.mem_jacobson_iff.mpr fun r ↦ WittVector.isUnit_iff_isUnit_coeff_zero.mpr ?_
    rw [← WittVector.constantCoeff_apply, map_add, map_mul, map_one,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    exact Ring.mem_jacobson_iff.mp h0 (r.coeff 0)
  · rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply, map_natCast]
    have hu : IsUnit ((n.divMaxPow p : ℕ) : ZMod p) := isUnit_iff_ne_zero.mpr fun h0 ↦
      Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hn ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    simpa using hu.map (ZMod.castHom (dvd_refl p) (PreTilt (𝒪[C]) p))
  · rw [← c.coe_frobE]
    simpa using map_dvd c.S.subtype (c.z_dvd_frobE_sub_p (b + 1))

/-- The exponents of the successive approximation: `v_p((n + 1)!) = v_p(n + 1) + v_p(n!)`, and
`v_p(m!) ≤ m`. -/
private theorem sub_padicValNat_factorial_add_two (p : ℕ) [Fact p.Prime] (n : ℕ) :
    n - padicValNat p n.factorial + 2 =
      (n + 1 - padicValNat p (n + 1).factorial) + padicValNat p (n + 1) + 1 := by
  simp only [Nat.padicValNat_def]
  have h1 : multiplicity p (n + 1).factorial =
      multiplicity p (n + 1) + multiplicity p n.factorial := by
    rw [Nat.factorial_succ, multiplicity_mul (Nat.prime_iff.mp Fact.out)
      (Nat.finiteMultiplicity_iff.mpr ⟨(Fact.out : p.Prime).ne_one,
        Nat.mul_pos n.succ_pos n.factorial_pos⟩)]
  have h2 := multiplicity_factorial_le p (n + 1)
  have h3 := multiplicity_factorial_le p n
  omega

section RadiusStep

variable {d : Type*} [Fintype d] [DecidableEq d]

include hε in
/-- **One step of the radius lemma.** Let `Y` over `B⁺_max` and `G` over `A_inf` satisfy
`σ Y = Y G`, with `z φ⁻¹(μ)` dividing every entry of `G - 1`. If `q Y_i - z ^ (n + 1) R` comes
from a row over `A_inf`, for a row `R` over `S_B`, then each `p ^ (v + 1) R_j` lies in
`S + z S_B`, where `v = v_p(n + 1)`. -/
private theorem exists_algebraMap_eq_natCast_pow_mul_sub_z_mul {σ₀ : W →+* W}
    {σ : BMaxPlus p ε →+* BMaxPlus p ε} (hσ : ∀ a, σ (ι a) = ι (σ₀ a))
    (hσz : σ₀ c.z = teichmuller p ε * c.z) (hdiv : ∀ y ∈ c.SB ε, ι (c.z * τ) ∣ σ y - y)
    {G : Matrix d d W}
    {Y : Matrix d d (BMaxPlus p ε)} (hY : Y.map σ = Y * G.map ι)
    (hG : ∀ i j, ι (c.z * τ) ∣ ι ((G - 1) i j)) {i : d} {n q : ℕ} {A : d → W}
    {R : d → BMaxPlus p ε} (hR : ∀ j, R j ∈ c.SB ε)
    (hA : ∀ j, ι (A j) = q * Y i j - ι c.z ^ (n + 1) * R j) (j : d) :
    ∃ s : c.S, ∃ w ∈ c.SB ε,
      algebraMap c.S (BMaxPlus p ε) s = p ^ (padicValNat p (n + 1) + 1) * R j - ι c.z * w := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hE := c.associated_E_xi ε hε
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  obtain ⟨α, β, hα⟩ := c.exists_mul_eq_mul_teichmuller_pow_sub_one hε (n := n + 1)
    n.succ_ne_zero
  set v := padicValNat p (n + 1)
  obtain ⟨r, hr⟩ := c.z_dvd_E_sub_p
  -- `z φ⁻¹(μ)` divides `∑ R_l (G - 1)_lj - [ε] ^ (n + 1) (σ R_j - R_j)`
  obtain ⟨D, hD⟩ : ι (c.z * τ) ∣ ∑ l, R l * ι ((G - 1) l j) -
      ι (teichmuller p ε) ^ (n + 1) * (σ (R j) - R j) :=
    dvd_sub (Finset.dvd_sum fun l _ ↦ (hG l j).mul_left (R l)) ((hdiv _ (hR j)).mul_left _)
  -- in `∑ A_l G_lj - σ A_j` the terms in `Y` cancel
  have hsum : ∑ l, ι (A l) * ι (G l j) = q * σ (Y i j) -
      ι c.z ^ (n + 1) * (∑ l, R l * ι ((G - 1) l j) + R j) := by
    have hYij : σ (Y i j) = ∑ l, Y i l * ι (G l j) := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hY i) j
    have hRG : ∑ l, R l * ι (G l j) = ∑ l, R l * ι ((G - 1) l j) + R j := by
      simp [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [hA, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hYij, ← hRG]
  have hσA : ι (σ₀ (A j)) = q * σ (Y i j) -
      (ι (teichmuller p ε) * ι c.z) ^ (n + 1) * σ (R j) := by
    rw [← hσ, hA]
    simp only [map_sub, map_mul, map_natCast, map_pow, hσ, hσz]
  have hα' := congrArg ι hα
  have hr' := congrArg ι hr
  simp only [map_mul, map_add, map_pow, map_natCast, map_sub, map_one] at hα' hr' hD
  set N : W := ∑ l, A l * G l j - σ₀ (A j)
  set w : BMaxPlus p ε := ι α * D - ι ((p : W) ^ v * r + β * c.E) * R j
  have hN : ι (α * N) = ι (τ * c.z ^ (n + 1)) * (p ^ (v + 1) * R j - ι c.z * w) := by
    simp only [N, w, map_mul, map_sub, map_sum, map_add, map_pow, map_natCast]
    linear_combination ι α * hsum - ι α * hσA - ι α * ι c.z ^ (n + 1) * hD -
      ι c.z ^ (n + 1) * R j * hα' + ι τ * ι c.z ^ (n + 1) * R j * (p : BMaxPlus p ε) ^ v * hr'
  -- divide by `φ⁻¹(μ) z ^ (n + 1)` in `A_inf`, and project to `S_B`
  obtain ⟨x, hx⟩ := c.frobeniusEquiv_symm_mu_mul_z_pow_dvd_of_algebraMap_dvd hε (n := n + 1)
    (k := 0) (a := α * N) (by rw [pow_zero, one_mul, hN]; exact dvd_mul_right _ _)
  have hreg : ι (τ * c.z ^ (n + 1)) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [map_mul, map_pow]
    exact mul_mem (BMaxPlus.algebraMap_frobeniusEquiv_symm_mu_mem_nonZeroDivisors p ε hξ)
      (pow_mem (c.algebraMap_z_mem_nonZeroDivisors hε) _)
  have hxQ' : ι (τ * c.z ^ (n + 1)) * ι x =
      ι (τ * c.z ^ (n + 1)) * (p ^ (v + 1) * R j - ι c.z * w) := by
    rw [← map_mul, ← hx, hN]
  have hxQ := (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left hxQ'
  refine ⟨(c.adicBasis hϖ).coord (c.oneIndex hϖ) x,
    c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) w, c.extendedCoord_mem_SB hξ hE hϖ _ _, ?_⟩
  have h := congrArg (c.extendedCoord hξ hE hϖ (c.oneIndex hϖ)) hxQ
  rwa [c.extendedCoord_algebraMap, map_sub,
    c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (c.algebraMap_mem_SB ε c.z_mem_S),
    c.extendedCoord_oneIndex_eq_self hξ hE hϖ
      (mul_mem (pow_mem (natCast_mem _ p) _) (hR j)), ← algebraMap_S_eq] at h

include hε in
/-- **Approximation step of the radius lemma.** Under the hypotheses of
`exists_algebraMap_eq_natCast_pow_mul_sub_z_mul`, let `ev : S⟦X⟧ → B⁺_max` send `X` to
`z ^ (p ^ l) / p ^ 2`. Then `p ^ (n - v_p(n!) + 2) φ ^ l (R_j)` is a value of `ev` plus `ev X` times
the corresponding term for a row `R'` at order `n + 1`. -/
private theorem exists_iterate_frobenius_approx_step {σ₀ : W →+* W}
    {σ : BMaxPlus p ε →+* BMaxPlus p ε} (hσ : ∀ a, σ (ι a) = ι (σ₀ a))
    (hσz : σ₀ c.z = teichmuller p ε * c.z) (hdiv : ∀ y ∈ c.SB ε, ι (c.z * τ) ∣ σ y - y)
    {l : ℕ} {ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε} (hX : ι c.z ^ p ^ l = p ^ 2 * ev X)
    {G : Matrix d d W} {Y : Matrix d d (BMaxPlus p ε)} (hY : Y.map σ = Y * G.map ι)
    (hG : ∀ i j, ι (c.z * τ) ∣ ι ((G - 1) i j)) {i j : d} {n q : ℕ} {A : d → W}
    {R : d → BMaxPlus p ε} (hR : ∀ k, R k ∈ c.SB ε)
    (hA : ∀ k, ι (A k) = q * Y i k - ι c.z ^ (n + 1) * R k) :
    ∃ (F : c.S⟦X⟧) (R' : d → BMaxPlus p ε) (q' : ℕ) (A' : d → W), (∀ k, R' k ∈ c.SB ε) ∧
      (∀ k, ι (A' k) = q' * Y i k - ι c.z ^ (n + 1 + 1) * R' k) ∧
      p ^ (n - padicValNat p n.factorial + 2) * (BMaxPlus.frobenius p ε)^[l] (R j) =
        ev F + ev X * (p ^ (n + 1 - padicValNat p (n + 1).factorial + 2) *
          (BMaxPlus.frobenius p ε)^[l] (R' j)) := by
  choose s R' hR' hs using
    c.exists_algebraMap_eq_natCast_pow_mul_sub_z_mul hε hσ hσz hdiv hY hG hR hA
  set v := padicValNat p (n + 1)
  set a := n + 1 - padicValNat p (n + 1).factorial
  refine ⟨PowerSeries.C (p ^ a * c.frobenius^[l] (s j)), R', p ^ (v + 1) * q,
    fun k ↦ p ^ (v + 1) * A k + c.z ^ (n + 1) * s k, hR', fun k ↦ ?_, ?_⟩
  · -- the new row is `p ^ (v + 1) A + z ^ (n + 1) s`, and `p ^ (v + 1) R - s = z R'`
    have hsk := hs k
    rw [algebraMap_S_eq] at hsk
    simp only [map_add, map_mul, map_pow, map_natCast, hA, hsk, Nat.cast_mul, Nat.cast_pow]
    ring
  · -- apply `φ ^ l` to `hs j`; the factor `p ^ 2` turns `ev X` into `φ ^ l (z)`
    have hz : (BMaxPlus.frobenius p ε)^[l] (ι c.z) = ι c.z ^ p ^ l := by
      have h := c.iterate_frobenius_algebraMap_S ε l ⟨c.z, c.z_mem_S⟩
      rwa [c.frobenius_iterate_z, map_pow, algebraMap_S_eq] at h
    have hφ := congrArg (BMaxPlus.frobenius p ε)^[l] (hs j)
    rw [c.iterate_frobenius_algebraMap_S, iterate_map_sub, iterate_map_mul, iterate_map_mul,
      iterate_map_pow, Function.iterate_fixed (map_natCast _ p), hz, hX] at hφ
    rw [sub_padicValNat_factorial_add_two, C_eq_algebraMap, AlgHom.commutes, map_mul, map_pow,
      map_natCast]
    linear_combination (-(p : BMaxPlus p ε) ^ a) * hφ

include hε in
/-- **Successive approximation in the radius lemma.** Let `ev : S⟦X⟧ → B⁺_max` send `X` to
`z ^ (p ^ l) / p ^ 2`, let `σ Y = Y G` with `z φ⁻¹(μ)` dividing every entry of `G - 1`, and let
`Y = 1 + z R` with `R` over `S_B`. Then every `p ^ 2 φ ^ l (R_ij)` is a value of `ev`. -/
private theorem exists_eval_eq_natCast_sq_mul_iterate_frobenius {σ₀ : W →+* W}
    {σ : BMaxPlus p ε →+* BMaxPlus p ε} (hσ : ∀ a, σ (ι a) = ι (σ₀ a))
    (hσz : σ₀ c.z = teichmuller p ε * c.z) (hdiv : ∀ y ∈ c.SB ε, ι (c.z * τ) ∣ σ y - y)
    {l : ℕ} {ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε} (hX : ι c.z ^ p ^ l = p ^ 2 * ev X)
    (hz : ι c.z ∣ ev X) {G : Matrix d d W} {Y R : Matrix d d (BMaxPlus p ε)}
    (hY : Y.map σ = Y * G.map ι) (hG : ∀ i j, ι (c.z * τ) ∣ ι ((G - 1) i j))
    (hR : ∀ i j, R i j ∈ c.SB ε) (hYR : Y = 1 + ι c.z • R) (i j : d) :
    ∃ F : c.S⟦X⟧, ev F = p ^ 2 * (BMaxPlus.frobenius p ε)^[l] (R i j) := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hE := c.associated_E_xi ε hε
  -- `B⁺_max` is `ev X`-adically Hausdorff, as `z` divides `ev X`
  have : IsHausdorff (Ideal.span {ev X}) (BMaxPlus p ε) :=
    ⟨fun x hx ↦ c.eq_zero_of_forall_z_pow_dvd hξ hE fun n ↦ (pow_dvd_pow_of_dvd hz n).trans
      (by simpa using (TauCeti.sModEq_span_singleton_pow_iff _ _ _ n).mp (hx n))⟩
  -- the rows `R'` over `S_B` with `q Y_i - z ^ (n + 1) R'` coming from `A_inf`
  let Row : Type _ := {x : ℕ × (d → BMaxPlus p ε) // (∀ k, x.snd k ∈ c.SB ε) ∧
    ∃ q : ℕ, ∃ A : d → W, ∀ k, ι (A k) = q * Y i k - ι c.z ^ (x.fst + 1) * x.snd k}
  let g (x : Row) : BMaxPlus p ε := p ^ (x.val.fst - padicValNat p x.val.fst.factorial + 2) *
    (BMaxPlus.frobenius p ε)^[l] (x.val.snd j)
  have hstart (k : d) : ι ((1 : Matrix d d W) i k) = ((1 : ℕ) : BMaxPlus p ε) * Y i k -
      ι c.z ^ (0 + 1) * R i k := by
    rw [hYR]
    by_cases hik : i = k <;> simp [Matrix.one_apply, hik, -algebraMap_smul]
  have step (x : Row) : ∃ (F : c.S⟦X⟧) (y : Row), g x = ev.toAddMonoidHom F + ev X • g y := by
    obtain ⟨⟨n, R'⟩, hR', q, A, hA⟩ := x
    obtain ⟨F, R'', q', A', hR'', hA', h⟩ :=
      c.exists_iterate_frobenius_approx_step hε hσ hσz hdiv hX hY hG (j := j) hR' hA
    exact ⟨F, ⟨(n + 1, R''), hR'', q', A', hA'⟩, h⟩
  obtain ⟨F, hF⟩ := TauCeti.IsDerivedComplete.mem_range_of_approx
    (TauCeti.IsDerivedComplete.of_isAdicComplete (I := Ideal.span {(X : c.S⟦X⟧)}))
    (Ideal.mem_span_singleton_self X) ev.toAddMonoidHom
    (fun m ↦ by simp [smul_eq_mul]) g step ⟨(0, R i), fun k ↦ hR i k, 1, _, hstart⟩
  exact ⟨F, by simpa [g] using hF⟩

omit [Fintype d] [DecidableEq d] in
include hε in
/-- Every matrix `M` over `S_B` is `B + z Y` for a matrix `Y` over `S_B` and a matrix `B` whose
entries are powers of `1 / p` times Witt vectors of constants of the chart. -/
private theorem exists_eq_add_z_smul {M : Matrix d d (BMaxPlus p ε)} (hM : ∀ i j, M i j ∈ c.SB ε) :
    ∃ B Y : Matrix d d (BMaxPlus p ε),
      (∀ i j, ∃ (m : ℕ) (w : WittVector p (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f)),
        (p : BMaxPlus p ε) ^ m * B i j =
          ι (WittVector.map (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) ∧
      (∀ i j, Y i j ∈ c.SB ε) ∧ M = B + ι c.z • Y := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hE := c.associated_E_xi ε hε
  set u : BMaxPlus p ε := ↑(BMaxPlus.isUnit_natCast p ε).unit⁻¹
  have hpu (m : ℕ) : (p : BMaxPlus p ε) ^ m * u ^ m = 1 := by
    rw [← mul_pow, IsUnit.mul_val_inv, one_pow]
  choose m w y hy hdec using fun i j ↦
    (c.eventually_exists_natCast_pow_mul_eq_add_z_mul hξ hE (hM i j)).exists
  refine ⟨Matrix.of fun i j ↦ u ^ m i j *
      ι (WittVector.map (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype (w i j)),
    Matrix.of fun i j ↦ u ^ m i j * y i j,
    fun i j ↦ ⟨m i j, w i j, by rw [Matrix.of_apply, ← mul_assoc, hpu, one_mul]⟩,
    fun i j ↦ mul_mem (pow_mem (c.inv_natCast_mem_SB ε) _) (hy i j), ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  linear_combination u ^ m i j * hdec i j - M i j * hpu (m i j)

include hε in
/-- **Correction by constants.** Let `Z` over `S_B` satisfy `Z' Z = E ^ h`. Then there is a matrix
`B`, each entry a power of `1 / p` times the Witt vector of a constant of the chart, with
`B Z = 1 + z R` for a matrix `R` over `S_B`. -/
private theorem exists_mul_eq_one_add_z_smul {Z Z' : Matrix d d (BMaxPlus p ε)} {h : ℕ}
    (hZ : ∀ i j, Z i j ∈ c.SB ε)
    (hZ' : Z' * Z = ι c.E ^ h • (1 : Matrix d d (BMaxPlus p ε))) :
    ∃ B R : Matrix d d (BMaxPlus p ε),
      (∀ i j, ∃ (m : ℕ) (w : WittVector p (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f)),
        (p : BMaxPlus p ε) ^ m * B i j =
          ι (WittVector.map (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) ∧
      (∀ i j, R i j ∈ c.SB ε) ∧ B * Z = 1 + ι c.z • R := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hE := c.associated_E_xi ε hε
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  set π := c.extendedCoord hξ hE hϖ (c.oneIndex hϖ)
  set u : BMaxPlus p ε := ↑(BMaxPlus.isUnit_natCast p ε).unit⁻¹
  have hu : u ∈ c.SB ε := c.inv_natCast_mem_SB ε
  have hpu : (p : BMaxPlus p ε) ^ h * u ^ h = 1 := by
    rw [← mul_pow, IsUnit.mul_val_inv, one_pow]
  -- `E ^ h = p ^ h + z q` in `S`
  obtain ⟨q, hq⟩ : (⟨c.z, c.z_mem_S⟩ : c.S) ∣ ⟨c.E, c.E_mem_S⟩ ^ h - (p : c.S) ^ h := by
    rw [← c.frobE_zero]
    exact (c.z_dvd_frobE_sub_p 0).trans (sub_dvd_pow_sub_pow _ _ h)
  have hq' := congrArg (algebraMap c.S (BMaxPlus p ε)) hq
  simp only [map_sub, map_pow, map_natCast, map_mul, algebraMap_S_eq] at hq'
  -- `M = π(u ^ h Z')` satisfies `M Z = π(u ^ h E ^ h) = 1 + z u ^ h q`
  set M : Matrix d d (BMaxPlus p ε) := Matrix.of fun i k ↦ π (u ^ h * Z' i k)
  have hMZ : M * Z = (1 + ι c.z * (u ^ h * algebraMap c.S (BMaxPlus p ε) q)) • 1 := by
    ext i j
    have h1 : (M * Z) i j = π (u ^ h * (Z' * Z) i j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show u ^ h * (Z' i k * Z k j) = Z k j * (u ^ h * Z' i k) by ring,
        c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (hZ k j), mul_comm]
      rfl
    simp only [h1, hZ', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, mul_one, c.extendedCoord_oneIndex_eq_self hξ hE hϖ
        (mul_mem (pow_mem hu _) (pow_mem (c.algebraMap_E_mem_SB ε) _)), algebraMap_S_eq]
      linear_combination u ^ h * hq' + hpu
    · simp
  -- write `M = B + z Y` with `B` constant, so that `B Z = 1 + z (u ^ h q - Y Z)`
  obtain ⟨B, Y, hB, hY, hMB⟩ := c.exists_eq_add_z_smul hε (M := M) fun i k ↦
    c.extendedCoord_mem_SB hξ hE hϖ _ _
  refine ⟨B, (u ^ h * algebraMap c.S (BMaxPlus p ε) q) • 1 - Y * Z, hB, fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply]
    exact sub_mem (mul_mem (mul_mem (pow_mem hu _) ((c.SB ε).algebraMap_mem q))
      (by split_ifs <;> simp)) (sum_mem fun k _ ↦ mul_mem (hY i k) (hZ k j))
  · rw [show B = M - ι c.z • Y by rw [hMB, add_sub_cancel_right], Matrix.sub_mul, hMZ,
      Matrix.smul_mul, smul_sub, smul_smul, add_smul, one_smul, add_sub_assoc]

include hε in
/-- If `σ Z = Z G` with `Z' Z = E ^ h` and `Z` over `S_B`, then `z φ⁻¹(μ)` divides every entry of
`G - 1`, as `E ^ h (G - 1) = Z' (σ Z - Z)`. -/
private theorem dvd_sub_one_apply {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hdiv : ∀ y ∈ c.SB ε, ι (c.z * τ) ∣ σ y - y) {Z Z' : Matrix d d (BMaxPlus p ε)} {h : ℕ}
    (hZ : ∀ i j, Z i j ∈ c.SB ε)
    (hZ' : Z' * Z = ι c.E ^ h • (1 : Matrix d d (BMaxPlus p ε))) {G : Matrix d d W}
    (hG : Z.map σ = Z * G.map ι) (i j : d) : ι (c.z * τ) ∣ ι ((G - 1) i j) := by
  have hM : Z' * (Z.map σ - Z) = ι c.E ^ h • (G.map ι - 1) := by
    rw [hG, Matrix.mul_sub, ← Matrix.mul_assoc, hZ', Matrix.smul_mul, Matrix.one_mul, smul_sub]
  have h1 : ι (c.E ^ h * (G - 1) i j) = (Z' * (Z.map σ - Z)) i j := by
    rw [hM]
    by_cases hij : i = j <;> simp [hij, Matrix.sub_apply, mul_sub]
  refine map_dvd ι ?_
  rw [mul_comm, ← pow_one c.z]
  refine c.frobeniusEquiv_symm_mu_mul_z_pow_dvd_of_algebraMap_dvd hε (k := h) ?_
  rw [h1, pow_one, mul_comm]
  exact Finset.dvd_sum fun k _ ↦ (hdiv _ (hZ k j)).mul_left _


include hε in
/-- For `3 e ≤ p ^ l` there is an `S`-algebra map `ev₀ : S⟦X⟧ → A_max` with
`z ^ (p ^ l) = p ^ 2 ev₀ X` in `B⁺_max`: it evaluates at `X = p T`, where `z ^ (p ^ l) = p ^ 3 T`
in the `p`-adically complete ring `A_max`. -/
private theorem exists_aMax_eval {l : ℕ} (hl : 3 * c.e ≤ p ^ l) :
    ∃ ev₀ : c.S⟦X⟧ →ₐ[c.S] AMax p ε,
      ι c.z ^ p ^ l = p ^ 2 * algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ X) := by
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  obtain ⟨T, hT⟩ := c.exists_algebraMap_z_pow_eq hε (n := 3) (N := p ^ l) (by rwa [mul_comm])
  have hpT : (p : AMax p ε) * T ∈ Ideal.span {(p : AMax p ε)} :=
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ T)
  refine ⟨{ PowerSeries.adicEval₂Hom (algebraMap c.S (AMax p ε)) _ hpT with
    commutes' := fun r ↦ by
      simp [PowerSeries.adicEval₂Hom_C] }, ?_⟩
  simp only [AlgHom.coe_mk, PowerSeries.adicEval₂Hom_X]
  rw [← map_pow, IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε), hT, map_mul,
    map_mul, map_pow, map_natCast]
  ring

include hε in
/-- **Spanning by integral vectors.** Let `ev₀ : S⟦X⟧ → A_max` send `X` to `z ^ (p ^ l) / p ^ 2`
and let `V` be invertible over `S⟦X⟧`. If `e N ≤ p ^ l δ`, the `y ∈ S ^ d` with `ev₀ V y` natural
modulo `E ^ N` span a submodule containing `p ^ (4 δ) S ^ d`. -/
private theorem pow_nsmul_mem_span_natCongruentSet_of_eval {l : ℕ}
    {ev₀ : c.S⟦X⟧ →ₐ[c.S] AMax p ε}
    (hX : ι c.z ^ p ^ l = p ^ 2 * algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ X))
    (V : (Matrix d d c.S⟦X⟧)ˣ) {N δ : ℕ} (hN : c.e * N ≤ p ^ l * δ) (x : d → c.S) :
    p ^ (4 * δ) • x ∈ Submodule.span c.S (Matrix.natCongruentSet c.S
      ((V.val.map ev₀).map (algebraMap (AMax p ε) (BMaxPlus p ε))) (Ideal.span {ι c.E ^ N})) := by
  have hξ := PreTilt.isSMulRegular_xi_of_untilt_ne_one ε (hε.ne_one (Fact.out : p.Prime).one_lt)
  have hE := c.associated_E_xi ε hε
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  set ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε :=
    (IsScalarTower.toAlgHom c.S (AMax p ε) (BMaxPlus p ε)).comp ev₀
  set z' : c.S := ⟨c.z, c.z_mem_S⟩ ^ p ^ l
  have hz' : algebraMap c.S (BMaxPlus p ε) z' = ι c.z ^ p ^ l := by
    rw [map_pow, algebraMap_S_eq]
  have hXS : algebraMap c.S (BMaxPlus p ε) z' = algebraMap c.S (BMaxPlus p ε) ((p : c.S) ^ 2) *
      ev X := by
    rw [hz', hX, map_pow, map_natCast]
    rfl
  -- `B⁺_max` is `z ^ (p ^ l)`-adically Hausdorff, so the projection to `S_B` fixes values of `ev`
  have : IsHausdorff (Ideal.span {algebraMap c.S (BMaxPlus p ε) z'}) (BMaxPlus p ε) :=
    ⟨fun y hy ↦ c.eq_zero_of_forall_z_pow_dvd hξ hE fun n ↦
      (pow_dvd_pow_of_dvd (hz' ▸ dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
        n).trans
        (by simpa using (TauCeti.sModEq_span_singleton_pow_iff _ _ _ n).mp (hy n))⟩
  set π := c.extendedCoord hξ hE hϖ (c.oneIndex hϖ)
  have hπ (G : c.S⟦X⟧) : π (ev G) = ev G :=
    ev.map_eval_eq_of_isUnit_of_isHausdorff hXS (by
      rw [map_pow, map_natCast]; exact (BMaxPlus.isUnit_natCast p ε).pow 2) π
      (c.extendedCoord_oneIndex_eq_self hξ hE hϖ (one_mem _)) G
  -- the tail `z ^ (p ^ l δ) ev G` lies in `p ^ N A_max`, so it is in `S + E ^ N S_B`
  have htail (G : c.S⟦X⟧) : ∃ a : c.S, algebraMap c.S (BMaxPlus p ε) a -
      algebraMap c.S (BMaxPlus p ε) z' ^ δ * ev G ∈ Ideal.span {ι c.E ^ N} := by
    obtain ⟨y, hy⟩ := c.exists_algebraMap_z_pow_eq hε (n := N) (N := p ^ l * δ) hN
    obtain ⟨s, w, -, hs⟩ := c.exists_natCast_pow_mul_extendedCoord_eq_add hξ hE hϖ (c.oneIndex hϖ)
      ⟨c.E, c.E_mem_S⟩ (b := 0) (by simpa using hE.dvd) (y * ev₀ G) N
    have hy' : (p : BMaxPlus p ε) ^ N * algebraMap (AMax p ε) (BMaxPlus p ε) (y * ev₀ G) =
        algebraMap c.S (BMaxPlus p ε) z' ^ δ * ev G := by
      rw [hz', ← pow_mul, ← map_pow, IsScalarTower.algebraMap_apply W (AMax p ε) (BMaxPlus p ε),
        hy, map_mul, map_mul, map_pow, map_natCast, mul_assoc]
      rfl
    rw [← c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem (natCast_mem _ p) N), hy',
      c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem ((c.SB ε).algebraMap_mem z') δ), hπ,
      c.algebraMap_S_eq ε ⟨c.E, c.E_mem_S⟩] at hs
    dsimp only at hs
    exact ⟨s, Ideal.mem_span_singleton.mpr ⟨-w, by linear_combination -hs⟩⟩
  have h := ev.pow_nsmul_mem_span_natCongruentSet_of_eval (Ideal.span {ι c.E ^ N}) (q := p ^ 2)
    (by rw [hXS, map_pow, map_natCast, Nat.cast_pow]) V htail x
  rw [← pow_mul, show 2 * (2 * δ) = 4 * δ by ring] at h
  rw [Matrix.map_map]
  exact h

include hε in
/-- **Conclusion of the radius lemma.** Let `ev₀ : S⟦X⟧ → A_max` send `X` to `z ^ (p ^ l) / p ^ 2`,
let every ring endomorphism of `B⁺_max` fixing the constants of the chart fix `φ ^ l (B)`, and let
`φ ^ l (B) φ ^ l (Z) = ev₀ U` for an invertible `U` over `S⟦X⟧`. Then `Z` has a radius
factorization with `C = (p ^ b φ ^ l (B))⁻¹`. -/
private theorem exists_isRadiusFactorization_of_map_mul_eq {Z B : Matrix d d (BMaxPlus p ε)}
    {l : ℕ} (b : ℕ) {ev₀ : c.S⟦X⟧ →ₐ[c.S] AMax p ε}
    (hX : ι c.z ^ p ^ l = p ^ 2 * algebraMap (AMax p ε) (BMaxPlus p ε) (ev₀ X))
    (hB : ∀ σ' : BMaxPlus p ε →+* BMaxPlus p ε, (∀ w, σ' (ι (WittVector.map
      (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) = ι (WittVector.map
        (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) →
      ∀ i j, σ' ((BMaxPlus.frobenius p ε)^[l] (B i j)) = (BMaxPlus.frobenius p ε)^[l] (B i j))
    {U : Matrix d d c.S⟦X⟧} (hU : IsUnit U)
    (hBZ : B.map (BMaxPlus.frobenius p ε)^[l] * Z.map (BMaxPlus.frobenius p ε)^[l] =
      (U.map ev₀).map (algebraMap (AMax p ε) (BMaxPlus p ε))) :
    ∃ (V : (Matrix d d (AMax p ε))ˣ) (D : Matrix d d (BMaxPlus p ε)),
      c.IsRadiusFactorization ε Z l b V D := by
  set ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε :=
    (IsScalarTower.toAlgHom c.S (AMax p ε) (BMaxPlus p ε)).comp ev₀
  obtain ⟨e, he⟩ := exists_iterate_frobenius_E_eq c ε (ev := ev) hX
  set Φ := BMaxPlus.frobenius p ε ^ l
  have hΦ : ⇑Φ = (BMaxPlus.frobenius p ε)^[l] := RingHom.coe_pow _ _
  rw [← hΦ] at hBZ
  -- `D = p ^ b φ ^ l (B)` is invertible
  set D : Matrix d d (BMaxPlus p ε) := (p : BMaxPlus p ε) ^ b • B.map Φ
  have hD : IsUnit D.det := by
    have h : IsUnit (B.map Φ * Z.map Φ).det := by
      rw [hBZ, Matrix.map_map]
      change IsUnit (((algebraMap (AMax p ε) (BMaxPlus p ε)).comp
        (ev₀ : c.S⟦X⟧ →+* AMax p ε)).mapMatrix U).det
      rw [← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map _
    rw [Matrix.det_mul] at h
    rw [Matrix.det_smul]
    exact (((BMaxPlus.isUnit_natCast p ε).pow b).pow _).mul (isUnit_of_mul_isUnit_left h)
  -- `V = e ^ (-b) U`
  have hVs : IsUnit ((↑e⁻¹ : c.S⟦X⟧) ^ b • U) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact ((e⁻¹.isUnit.pow b).pow _).mul ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hV : ((hVs.unit : Matrix d d c.S⟦X⟧).map ev₀).map (algebraMap (AMax p ε) (BMaxPlus p ε)) =
      ev ↑e⁻¹ ^ b • (B.map Φ * Z.map Φ) := by
    rw [hBZ, IsUnit.unit_spec]
    ext i j
    simp [ev]
  set V : (Matrix d d (AMax p ε))ˣ :=
    Units.map (ev₀.toRingHom.mapMatrix : Matrix d d c.S⟦X⟧ →+* Matrix d d (AMax p ε)) hVs.unit
  have hVcoe : (V : Matrix d d (AMax p ε)) = (hVs.unit : Matrix d d c.S⟦X⟧).map ev₀ := rfl
  refine ⟨V, D⁻¹, ⟨fun σ' hσ' ↦ ?_, ?_, fun N δ hN x ↦ ?_⟩⟩
  · -- `σ'` fixes `D`, hence `D⁻¹`
    have hDσ : D.map σ' = D := by
      ext i j
      simp [D, hΦ, hB σ' hσ' i j]
    refine (Matrix.inv_eq_left_inv ?_).symm
    have h : (D⁻¹ * D).map σ' = 1 := by
      rw [Matrix.nonsing_inv_mul _ hD, Matrix.map_one _ (map_zero σ') (map_one σ')]
    rwa [Matrix.map_mul, hDσ] at h
  · have key : (p * ev ↑e) ^ b * ev ↑e⁻¹ ^ b = (p : BMaxPlus p ε) ^ b := by
      rw [← mul_pow, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    rw [he, ← hΦ, hVcoe, hV, Matrix.mul_smul, smul_smul, key, ← Matrix.mul_smul,
      ← Matrix.smul_mul]
    exact (Matrix.nonsing_inv_mul_cancel_left D _ hD).symm
  · rw [hVcoe]
    exact c.pow_nsmul_mem_span_natCongruentSet_of_eval hε hX hVs.unit hN x

include hε in
/-- **The radius lemma.** Let `τ₀` be a ring endomorphism of `𝒪[C]` fixing the constants of the
chart, with `τ₀(z) = [ε] z` in `A_inf`, and let `σ` be a ring endomorphism of `B⁺_max` commuting
with the Frobenius and extending the map of `A_inf` induced by `τ₀`; for instance, `τ₀` and `σ` are
the actions of a Galois element fixing the chart. Let `Z` over `S_B` and `Z'` over `B⁺_max` satisfy
`Z' Z = E ^ h`, and let `σ Z = Z G` for a matrix `G` over `A_inf`. If `3 e ≤ p ^ l`, then for every
`b` there are `V` invertible over `A_max` and `C` over `B⁺_max` with
`φ ^ l (Z) = φ ^ l (E) ^ b C V`, `C` fixed by every ring endomorphism fixing the constants, and,
whenever `e N ≤ p ^ l δ`, the `y ∈ S ^ d` with `V y` natural modulo `E ^ N` spanning at least
`p ^ (4 δ) S ^ d` (`TauCeti.Perfectoid.Chart.IsRadiusFactorization`). -/
theorem exists_isRadiusFactorization (τ₀ : 𝒪[C] →+* 𝒪[C])
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f, PreTilt.map p τ₀ x = x)
    (hz : WittVector.map (PreTilt.map p τ₀) c.z = teichmuller p ε * c.z)
    {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hσ : ∀ a, σ (ι a) = ι (WittVector.map (PreTilt.map p τ₀) a))
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {Z Z' : Matrix d d (BMaxPlus p ε)} {h : ℕ}
    (hZ : ∀ i j, Z i j ∈ c.SB ε)
    (hZ' : Z' * Z = ι c.E ^ h • (1 : Matrix d d (BMaxPlus p ε))) {G : Matrix d d W}
    (hG : Z.map σ = Z * G.map ι) {l : ℕ} (hl : 3 * c.e ≤ p ^ l) (b : ℕ) :
    ∃ (V : (Matrix d d (AMax p ε))ˣ) (D : Matrix d d (BMaxPlus p ε)),
      c.IsRadiusFactorization ε Z l b V D := by
  -- `τ₀` fixes `θ (z)`, so `σ` moves `S_B` by multiples of `z φ⁻¹(μ)`
  have hθz : τ₀ (fontaineTheta (𝒪[C]) p c.z) = fontaineTheta (𝒪[C]) p c.z := by
    rw [← WittVector.theta_natural, hz, map_mul, fontaineTheta_teichmuller,
      PreTilt.untilt_eq_one_of_isPrimitiveRoot ε hε, one_mul]
  have hdiv (y : BMaxPlus p ε) (hy : y ∈ c.SB ε) : ι (c.z * τ) ∣ σ y - y :=
    c.z_mul_frobeniusEquiv_symm_mu_dvd_map_sub hε τ₀ hconst hθz hσ hφ hy
  -- evaluate at `X = z ^ (p ^ l) / p ^ 2`, and correct `Z` by constants: `B Z = 1 + z R`
  obtain ⟨ev₀, hX⟩ := c.exists_aMax_eval hε hl
  set ev : c.S⟦X⟧ →ₐ[c.S] BMaxPlus p ε :=
    (IsScalarTower.toAlgHom c.S (AMax p ε) (BMaxPlus p ε)).comp ev₀
  have hzX : ι c.z ∣ ev X := ((BMaxPlus.isUnit_natCast p ε).pow 2).dvd_mul_left.mp
    (hX ▸ dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  obtain ⟨B, R, hB, hR, hBZ⟩ := c.exists_mul_eq_one_add_z_smul hε hZ hZ'
  have hBfix (σ' : BMaxPlus p ε →+* BMaxPlus p ε) (hσ' : ∀ w, σ' (ι (WittVector.map
      (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) = ι (WittVector.map
        (frobeniusFixedSubring (PreTilt (𝒪[C]) p) p f).subtype w)) (k : ℕ) (i j : d) :
      σ' ((BMaxPlus.frobenius p ε)^[k] (B i j)) = (BMaxPlus.frobenius p ε)^[k] (B i j) := by
    obtain ⟨m, w, hw⟩ := hB i j
    exact map_iterate_frobenius_eq_of_natCast_pow_mul_eq hw hσ' k
  have hBZσ : (B * Z).map σ = B * Z * G.map ι := by
    rw [Matrix.map_mul, hG, ← Matrix.mul_assoc]
    congr 2
    ext i j
    exact hBfix σ (fun w ↦ by rw [hσ, WittVector.map_map_subtype_eq _ _ hconst]) 0 i j
  -- `φ ^ l (B Z) = ev₀ (1 + X F)` for a matrix `F` over `S⟦X⟧`
  choose F hF using c.exists_eval_eq_natCast_sq_mul_iterate_frobenius hε hσ hz hdiv hX hzX hBZσ
    (c.dvd_sub_one_apply hε hdiv hZ hZ' hG) hR hBZ
  have hU : IsUnit (1 + (X : c.S⟦X⟧) • Matrix.of F) := by
    have h1 : (1 + (X : c.S⟦X⟧) • Matrix.of F).map PowerSeries.constantCoeff = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, h1, Matrix.det_one]
    exact isUnit_one
  exact c.exists_isRadiusFactorization_of_map_mul_eq hε b hX (fun σ' hσ' ↦ hBfix σ' hσ' l) hU
    (c.map_iterate_frobenius_mul_eq hX hBZ hF)

end RadiusStep

end PerfectoidField

end TauCeti.Perfectoid.Chart
