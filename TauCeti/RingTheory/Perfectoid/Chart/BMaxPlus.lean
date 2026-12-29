/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer
public import TauCeti.RingTheory.AdicCompletion.SaturatedExtension.Endomorphism
public import TauCeti.RingTheory.Perfectoid.Chart.AdicBasis
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Extension
import TauCeti.RingTheory.Ideal.ActionCongruence
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Approximation
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Divisibility
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction
import TauCeti.RingTheory.Perfectoid.Chart.Invariance
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta
import TauCeti.RingTheory.Perfectoid.FontaineTheta.RegularPair
import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Plus.Basic
import TauCeti.RingTheory.Perfectoid.PeriodRing.Theta
import TauCeti.RingTheory.WittVector.Primitive.FrobeniusUnits

/-!
# Extension of `S`-linear maps of `A_inf` to `B⁺_max`, and the ring `S_B` of a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`) with ring `S = c.S`,
`z = c.z` and `E = c.E`, and let `A_max` and `B⁺_max` be the period rings of `A`. The element `E`
generates the kernel of Fontaine's map `θ : A_inf → A`
(`TauCeti.Perfectoid.Chart.ker_fontaineTheta_eq_span_E`). Suppose that `p, E` is a weakly regular
sequence in `A_inf`. This holds if `p` is a nonzerodivisor of `A`
(`TauCeti.Perfectoid.Chart.isWeaklyRegular_natCast_E`).

Hence `p ^ n` divides `a ∈ A_inf` in `A_max` exactly when `a ∈ (p, E) ^ n A_inf`, and every element
of `A_max` is congruent modulo `p` to an element with a `p`-power multiple in `A_inf`. By the
extension principle `IsLocalizedModule.extendEnd`, every `S`-linear endomorphism of `A_inf` extends
uniquely to an `S`-linear endomorphism of `B⁺_max` that keeps the image of `A_max`. The ring `S_B`
is the set of `y ∈ B⁺_max` whose multiplication commutes with every `S`-linear endomorphism of
`B⁺_max` keeping the image of `A_max` (`Subalgebra.lmulCentralizer`). An additive map that keeps the
image of `A_max` and sends `A_inf` into `S_B` takes all its values in `S_B`, because an additive
map of `B⁺_max` that keeps the image of `A_max` and kills `A_inf` is zero; this gives
that the extended coordinates of `c.adicBasis` take their values in `S_B`, and that Frobenius maps
`S_B` into itself. `S_B` is closed under inverses of units of `B⁺_max`, so it contains `1/p` and
`1/φ(E)`, as `φ(E)` is `p` times a unit of `A_max`
(`WittVector.IsDistinguished.associated_natCast_map_frobenius`, `E` being distinguished).

Only the last two results, on division by an element `ν` of `A_inf`, use an element `ε ∈ A♭` such
that `xi p ε` generates the kernel of `θ`. Their proof uses an extension `B⁺_max → A[1/p]` of
`θ`. For the valuation ring of a perfectoid field and
`ε` a compatible system of `p`-power roots of unity with `(ε ^ (1 / p))♯` primitive, this is
`PreTilt.ker_fontaineTheta_eq_span_xi`.

## Main definitions

* `extendToBMaxPlus`: the extension of `S`-linear endomorphisms of `A_inf` to `B⁺_max`, an
  `S`-algebra homomorphism.
* `SB`: the ring `S_B` of the chart.
* `extendedCoord`: the extension of the `i`-th coordinate of `c.adicBasis`.

## Main results

* `exists_toAMaxₗ_eq_natCast_pow_smul_iff`: `p ^ n` divides `a` in `A_max` if and only if
  `a ∈ (p, E) ^ n • ⊤`.
* `eq_extendToBMaxPlus`: uniqueness of the extension.
* `mem_SB_iff`: the defining property of `S_B`.
* `frobenius_algebraMap_S`, `iterate_frobenius_algebraMap_S`, `iterate_frobenius_algebraMap_z`: the
  Frobenius of `B⁺_max` restricts on `S` to the Frobenius of the chart, and
  `φ ^ l (z) = z ^ (p ^ l)`.
* `map_iterate_frobenius_eq_of_natCast_pow_mul_eq`: a ring endomorphism of `B⁺_max` fixing the
  constants of the chart fixes `φ ^ k (y)` when `p ^ m y` is a constant.
* `map_mem_SB`: the criterion for taking values in `S_B`.
* `extendToBMaxPlus_apply_mul_of_mem_SB`: the extensions are `S_B`-linear.
* `isRegular_algebraMap_E`: the image of `E` in `B⁺_max` is regular.
* `exists_frobenius_extendToBMaxPlus_eq`: the extension of `φ⁻¹ g φ` is the Frobenius conjugate of
  the extension of `g`.
* `extendedCoord_oneIndex_eq_self`: the extended retraction onto `S` is the identity on `S_B`.
* `adjoin_E_div_p_le_SB`, `inv_natCast_mem_SB`, `inv_frobenius_E_mem_SB`, `frobenius_mem_SB`:
  `S[E/p] ⊆ S_B`, `1/p ∈ S_B`, `1/φ(E) ∈ S_B` and `φ(S_B) ⊆ S_B`.
* `algebraMap_padic_mem_SB`: `ℚ_p ⊆ S_B`.
* `eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul`: expansion of `B⁺_max` in the
  extended coordinates, modulo `p ^ m A_max`.
* `eq_zero_of_forall_extendedCoord_eq_zero`: the extended coordinates separate the elements of
  `B⁺_max`.
* `eventually_exists_natCast_pow_mul_eq_add_mul`: `p ^ m y = s + δ w` with `s ∈ S` and `w ∈ S_B`,
  for `δ ∈ S` dividing `E - p b`.
* `eventually_exists_natCast_pow_mul_eq_add_z_mul`: `p ^ m y = w + z x` with `w` a constant of the
  chart and `x ∈ S_B`, for `y ∈ S_B`.
* `algebraMap_dvd_map_sub`: `δ ∣ σ y - y` for `y ∈ S_B`, `δ ∈ S` dividing `E - p b`, and `σ` induced
  by an endomorphism of `A_inf` moving `S` by multiples of `δ`.
* `z_dvd_map_sub`: `z ∣ σ y - y` for `y ∈ S_B` and `σ` induced by an endomorphism of `A_inf` fixing
  the constants with `z ∣ σ z`, such as a Galois automorphism that fixes the constants of the chart.
* `algebraMap_E_dvd_map_sub`: `E ∣ σ y - y` for `y ∈ S_B` and `σ` induced by an endomorphism of
  `A_inf` moving `S` by multiples of `E`.
* `dvd_of_map_sub_eq_z_mul`, `z_mul_dvd_map_sub`: if moreover `σ` commutes with the Frobenius and
  `ν ∈ A_inf` divides every `a` with `θ (φ ^ (m + 1) a) = 0` for all `m`, then `σ y - y = z b`
  gives `ν ∣ b`, so `z ν ∣ σ y - y`.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.extendToBPlus`,
`New.Lift.Chart.bicommutant`, `New.Lift.Chart.eq_zero_of_map_ainfToBPlus_eq_zero`,
`New.Lift.Chart.extendToBPlus_mul`, `New.Lift.Chart.mem_bicommutant_of_mul`,
`New.Lift.Chart.extendedCoord_mem_bicommutant`,
`New.Lift.Chart.extendedCoord_oneIndex_eq_self`, `New.Lift.Chart.exists_bicommutant_mul_p_eq_one`,
`New.Lift.Chart.exists_bicommutant_mul_phi_E_eq_one`, `New.Lift.Chart.frobEnd_mem_bicommutant`,
`New.Lift.Chart.eventually_approx_sum_extendedCoord`,
`New.Lift.Chart.exists_pow_mul_extendedCoord_eq_add`,
`New.Lift.Chart.eventually_exists_pow_mul_eq_add_z_mul`, `New.Lift.Chart.z_dvd_sub`), stated for a
chart over any `p`-adically complete ring `A` such that `p, E` is weakly regular. The extension is
built from the general principle `IsLocalizedModule.extendEnd` instead of a graph saturation, the
Galois statement is made for ring endomorphisms of `B⁺_max` induced from `A_inf` with the needed
properties and the Frobenius statement for `BMaxPlus.frobenius`, both instead of the action of
`G_p`, and `φ(E) ∼ p` in `A_max` is computed from `E = z ^ e A(z) + p`.
`exists_frobenius_extendToBMaxPlus_eq` is adapted from
`New.Lift.Chart.frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm` in
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` of the same project.
`dvd_of_map_sub_eq_z_mul` and `z_mul_dvd_map_sub` are adapted from the lemmas before
`New.Lift.Chart.tau_mul_z_dvd_smul_sub` in `src/Lib/PadicHodge/RadiusLemma.lean` of the same
project, with the cyclotomic period `φ⁻¹(μ)` replaced by any `ν` passing the test by
`θ ∘ φ ^ (m + 1)`: write `σ y - y = z b`; as `φ` maps `S_B` into itself and commutes with `σ`,
`φ ^ (m + 1) (σ y - y)` is a multiple of `E`, which `θ` kills, while `θ (φ ^ (m + 1) z)` is a unit
of `A[1/p]` (`isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z`).
-/

public section

open _root_.WittVector
open RingTheory.Sequence (IsWeaklyRegular)
open TauCeti.periodMaxEnvelopeOfIdeal (Completion)
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- The map `A_inf → A_max`, as a linear map over the ring `S` of the chart. -/
noncomputable def toAMaxₗ : WittVector p (PreTilt A p) →ₗ[c.S] AMax p A :=
  (Algebra.linearMap (WittVector p (PreTilt A p)) (AMax p A)).restrictScalars c.S

/-- `c.toAMaxₗ` is the algebra map `A_inf → A_max`. -/
@[simp]
theorem toAMaxₗ_apply (a : WittVector p (PreTilt A p)) :
    c.toAMaxₗ a = algebraMap (WittVector p (PreTilt A p)) (AMax p A) a :=
  (rfl)

/-- `A_max` is `p`-adically complete as a module over the ring of the chart. -/
theorem isAdicComplete_aMax : IsAdicComplete (Ideal.span {(p : c.S)}) (AMax p A) := by
  have : IsAdicComplete (Ideal.span {(p : AMax p A)}) (AMax p A) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact (IsAdicComplete.span_natCast_iff (R := c.S) (S := AMax p A) (M := AMax p A) p).mpr this

/-- `p` is a nonzerodivisor on `A_max`, as an element of the ring of the chart. -/
theorem isSMulRegular_aMax : IsSMulRegular (AMax p A) (p : c.S) := by
  intro x y h
  simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
  exact Completion.isSMulRegular_natCast p _ h

/-- Every element of `A_max` is congruent modulo `p` to an element with a `p`-power multiple in the
image of `A_inf`. -/
theorem exists_toAMaxₗ_eq_natCast_pow_smul_sub (y : AMax p A) :
    ∃ (d : ℕ) (a : WittVector p (PreTilt A p)) (w : AMax p A),
      c.toAMaxₗ a = (p : c.S) ^ d • (y - (p : c.S) • w) := by
  obtain ⟨d, a, w, h⟩ := Completion.exists_algebraMap_eq_natCast_pow_mul_sub 1 y
  exact ⟨d, a, w, by simpa [Algebra.smul_def] using h⟩

/-- If `p, E` is weakly regular in `A_inf`, then `p ^ n` divides `a ∈ A_inf` in `A_max` if and only
if `a ∈ (p, E) ^ n A_inf`. -/
theorem exists_toAMaxₗ_eq_natCast_pow_smul_iff
    (hpE : IsWeaklyRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), c.E])
    (n : ℕ) (a : WittVector p (PreTilt A p)) :
    (∃ x : AMax p A, c.toAMaxₗ a = (p : c.S) ^ n • x) ↔
      a ∈ (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩} ^ n • ⊤ :
        Submodule c.S (WittVector p (PreTilt A p))) := by
  have hspan : (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩}).map
      (algebraMap c.S (WittVector p (PreTilt A p))) =
        RingHom.ker (fontaineTheta A p) ⊔ Ideal.span {(p : WittVector p (PreTilt A p))} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, Algebra.algebraMap_ofSubsemiring_apply,
      c.ker_fontaineTheta_eq_span_E, Ideal.span_insert, sup_comm]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, hspan,
    ← Completion.natCast_pow_dvd_algebraMap_iff (ξ := ⟨c.E, c.fontaineTheta_E⟩)
      c.ker_fontaineTheta_eq_span_E hpE, toAMaxₗ_apply]
  simp [dvd_iff_exists_eq_mul_right, Algebra.smul_def, mul_comm]

/-- The map `A_max → B⁺_max`, as a linear map over the ring of the chart. -/
noncomputable def toBMaxPlusₗ : AMax p A →ₗ[c.S] BMaxPlus p A :=
  (IsScalarTower.toAlgHom c.S (AMax p A) (BMaxPlus p A)).toLinearMap

/-- `c.toBMaxPlusₗ` is the algebra map `A_max → B⁺_max`. -/
@[simp]
theorem toBMaxPlusₗ_apply (y : AMax p A) :
    c.toBMaxPlusₗ y = algebraMap (AMax p A) (BMaxPlus p A) y :=
  (rfl)

/-- `B⁺_max` is the localization of `A_max` at the powers of `p`, as a module over `S`. -/
instance isLocalizedModule_toBMaxPlusₗ :
    IsLocalizedModule (Submonoid.powers (p : c.S)) c.toBMaxPlusₗ :=
  Localization.isLocalizedModule_toAlgHom_awayNatCast c.S p (AMax p A)

variable (hpE : IsWeaklyRegular (WittVector p (PreTilt A p))
  [(p : WittVector p (PreTilt A p)), c.E])

/-- Every `S`-linear endomorphism of `A_inf` extends uniquely to an `S`-linear endomorphism of
`B⁺_max` that keeps the image of `A_max`; this is the extension, as an `S`-algebra homomorphism. -/
noncomputable def extendToBMaxPlus :
    Module.End c.S (WittVector p (PreTilt A p)) →ₐ[c.S] Module.End c.S (BMaxPlus p A) :=
  have := c.isAdicComplete_aMax
  IsLocalizedModule.extendEnd c.toBMaxPlusₗ c.isSMulRegular_aMax
    c.exists_toAMaxₗ_eq_natCast_pow_smul_sub (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hpE)

/-- The extension of `g` agrees with `g` on the image of `A_inf`. -/
@[simp]
theorem extendToBMaxPlus_apply (g : Module.End c.S (WittVector p (PreTilt A p)))
    (a : WittVector p (PreTilt A p)) :
    c.extendToBMaxPlus hpE g (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (g a) := by
  have := c.isAdicComplete_aMax
  rw [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p A) (BMaxPlus p A),
    IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p A) (BMaxPlus p A),
    ← toAMaxₗ_apply, ← toAMaxₗ_apply, ← toBMaxPlusₗ_apply, ← toBMaxPlusₗ_apply]
  exact IsLocalizedModule.extendEnd_apply _ _ _ _ g a

/-- The extension of `g` keeps the image of `A_max`. -/
theorem extendToBMaxPlus_mapsTo (g : Module.End c.S (WittVector p (PreTilt A p))) :
    Set.MapsTo (c.extendToBMaxPlus hpE g) (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))) := by
  have := c.isAdicComplete_aMax
  exact IsLocalizedModule.extendEnd_mapsTo_range _ _ _ _ g

/-- The `S`-linear endomorphisms of `B⁺_max` that keep the image of `A_max`. -/
noncomputable def endsKeepingAMax : Set (Module.End c.S (BMaxPlus p A)) :=
  {G | Set.MapsTo G (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
    (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))}

/-- The ring `S_B` of the chart: the elements of `B⁺_max` whose multiplication commutes with every
`S`-linear endomorphism of `B⁺_max` that keeps the image of `A_max`. -/
noncomputable def SB : Subalgebra c.S (BMaxPlus p A) :=
  Subalgebra.lmulCentralizer c.S c.endsKeepingAMax

/-- `S_B` is the commutant of multiplication with the endomorphisms keeping the image of `A_max`. -/
theorem SB_def : c.SB = Subalgebra.lmulCentralizer c.S c.endsKeepingAMax :=
  (rfl)

/-- Membership in `c.endsKeepingAMax` is keeping the image of `A_max`. -/
theorem mem_endsKeepingAMax_iff {G : Module.End c.S (BMaxPlus p A)} :
    G ∈ c.endsKeepingAMax ↔ Set.MapsTo G (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))) :=
  Iff.rfl

/-- An element `y` lies in `S_B` if and only if `G (y * x) = y * G x` for every `S`-linear
endomorphism `G` of `B⁺_max` that keeps the image of `A_max` and every `x`. -/
theorem mem_SB_iff {y : BMaxPlus p A} :
    y ∈ c.SB ↔ ∀ G : Module.End c.S (BMaxPlus p A),
      Set.MapsTo G (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
        (Set.range (algebraMap (AMax p A) (BMaxPlus p A))) → ∀ x, G (y * x) = y * G x :=
  Subalgebra.mem_lmulCentralizer_iff c.S

/-- The algebra map from the ring of the chart to `B⁺_max` is the one from `A_inf`. -/
theorem algebraMap_S_eq (s : c.S) :
    algebraMap c.S (BMaxPlus p A) s =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (s : WittVector p (PreTilt A p)) := by
  rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p A),
    Algebra.algebraMap_ofSubsemiring_apply]

/-- The Frobenius of `B⁺_max` restricts on `S` to the Frobenius of the chart. -/
@[simp]
theorem frobenius_algebraMap_S (s : c.S) :
    BMaxPlus.frobenius p A (algebraMap c.S (BMaxPlus p A) s) =
      algebraMap c.S (BMaxPlus p A) (c.frobenius s) := by
  rw [algebraMap_S_eq, algebraMap_S_eq, BMaxPlus.frobenius_algebraMap_wittVector,
    c.coe_frobenius_apply]

/-- The iterates of the Frobenius of `B⁺_max` restrict on `S` to those of the Frobenius of the
chart. -/
@[simp]
theorem iterate_frobenius_algebraMap_S (l : ℕ) (s : c.S) :
    (BMaxPlus.frobenius p A)^[l] (algebraMap c.S (BMaxPlus p A) s) =
      algebraMap c.S (BMaxPlus p A) (c.frobenius^[l] s) :=
  ((Function.Semiconj.iterate_right (fun s ↦ (c.frobenius_algebraMap_S s).symm) l) s).symm

/-- In `B⁺_max`, `φ ^ l (z) = z ^ (p ^ l)`. -/
theorem iterate_frobenius_algebraMap_z (l : ℕ) :
    (BMaxPlus.frobenius p A)^[l] (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.z) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.z ^ p ^ l := by
  have h := c.iterate_frobenius_algebraMap_S l ⟨c.z, c.z_mem_S⟩
  rwa [c.frobenius_iterate_z, map_pow, algebraMap_S_eq] at h

/-- Let `p ^ m y` be the image in `B⁺_max` of the Witt vector of a constant of the chart. Then every
ring endomorphism of `B⁺_max` fixing these images fixes each `φ ^ k (y)`. -/
theorem map_iterate_frobenius_eq_of_natCast_pow_mul_eq {y : BMaxPlus p A} {m : ℕ}
    {w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)}
    (hy : (p : BMaxPlus p A) ^ m * y = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)
      (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w))
    {σ : BMaxPlus p A →+* BMaxPlus p A}
    (hσ : ∀ w, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)
      (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)) (k : ℕ) :
    σ ((BMaxPlus.frobenius p A)^[k] y) = (BMaxPlus.frobenius p A)^[k] y := by
  have hsc : Function.Semiconj (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype)
      (WittVector.frobenius (p := p)) (WittVector.frobenius (p := p)) :=
    WittVector.map_frobenius _
  have hk : (p : BMaxPlus p A) ^ m * (BMaxPlus.frobenius p A)^[k] y =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)
        (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
          (WittVector.frobenius^[k] w)) := by
    rw [← Function.iterate_fixed (map_natCast (BMaxPlus.frobenius p A) p) k, ← iterate_map_pow,
      ← iterate_map_mul, hy, BMaxPlus.iterate_frobenius_algebraMap_wittVector,
      (hsc.iterate_right k w)]
  refine ((BMaxPlus.isUnit_natCast p A).pow m).mul_left_cancel ?_
  rw [hk, ← hσ, ← hk, map_mul, map_pow, map_natCast]

/-- The image in `B⁺_max` of an element of the ring of the chart lies in `S_B`. -/
theorem algebraMap_mem_SB {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) s ∈ c.SB := by
  have h := c.SB.algebraMap_mem (⟨s, hs⟩ : c.S)
  rwa [algebraMap_S_eq] at h

/-- The inverse of `p` in `B⁺_max` lies in `S_B`. -/
theorem inv_natCast_mem_SB :
    (((BMaxPlus.isUnit_natCast p A).unit⁻¹ : (BMaxPlus p A)ˣ) : BMaxPlus p A) ∈ c.SB :=
  Subalgebra.inv_mem_lmulCentralizer c.S (u := (BMaxPlus.isUnit_natCast p A).unit)
    (by simp)

/-- If `v ∈ S_B` is left-regular and `v * y ∈ S_B`, then `y ∈ S_B`. -/
theorem mem_SB_of_isLeftRegular_mul {v y : BMaxPlus p A} (hv : v ∈ c.SB)
    (hreg : IsLeftRegular v) (hy : v * y ∈ c.SB) : y ∈ c.SB :=
  Subalgebra.mem_lmulCentralizer_of_isLeftRegular_mul c.S hv hreg hy

/-- The ring `S_B` contains the image of `ℚ_p`. -/
theorem algebraMap_padic_mem_SB (r : ℚ_[p]) :
    algebraMap ℚ_[p] (BMaxPlus p A) r ∈ c.SB := by
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : ℤ_[p])) r
  -- `p ^ n r = a` is a `p`-adic integer, and `ℤ_p` maps to the constants of the chart
  refine c.mem_SB_of_isLeftRegular_mul (v := (p : BMaxPlus p A) ^ n)
    (pow_mem (natCast_mem _ p) n) ((BMaxPlus.isUnit_natCast p A).pow n).isRegular.left ?_
  have ha : (p : BMaxPlus p A) ^ n * algebraMap ℚ_[p] (BMaxPlus p A) r =
      algebraMap ℤ_[p] (BMaxPlus p A) a := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BMaxPlus p A), ← h, mul_comm]
    simp
  rw [ha, IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p (PreTilt A p)) (BMaxPlus p A),
    PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] (WittVector p (PreTilt A p)))
      (TauCeti.WittVector.padicIntHom p (PreTilt A p)),
    ← TauCeti.WittVector.map_padicIntHom p (frobeniusFixedSubring (PreTilt A p) p f).subtype]
  exact c.algebraMap_mem_SB (c.map_subtype_mem_S _)

/-- The image of `E` in `B⁺_max` lies in `S_B`. -/
theorem algebraMap_E_mem_SB :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.E ∈ c.SB :=
  c.algebraMap_mem_SB c.E_mem_S

/-- `S_B` contains `S[E/p]`. -/
theorem adjoin_E_div_p_le_SB :
    Algebra.adjoin c.S {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.E *
      ((BMaxPlus.isUnit_natCast p A).unit⁻¹ : (BMaxPlus p A)ˣ)} ≤ c.SB :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (mul_mem c.algebraMap_E_mem_SB c.inv_natCast_mem_SB))

/-- **Uniqueness of the extension.** An `S`-linear endomorphism of `B⁺_max` that keeps the image
of `A_max` and agrees with `g` on the image of `A_inf` is the extension of `g`. -/
theorem eq_extendToBMaxPlus {g : Module.End c.S (WittVector p (PreTilt A p))}
    {G : Module.End c.S (BMaxPlus p A)}
    (hG : Set.MapsTo G (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))))
    (hGg : ∀ a, G (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (g a)) :
    G = c.extendToBMaxPlus hpE g := by
  have := c.isAdicComplete_aMax
  refine IsLocalizedModule.eq_extendEnd_of_comp_eq c.toBMaxPlusₗ c.isSMulRegular_aMax
    c.exists_toAMaxₗ_eq_natCast_pow_smul_sub (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hpE)
    (LinearMap.ext fun a ↦ ?_) hG
  simp only [LinearMap.comp_apply, toAMaxₗ_apply, toBMaxPlusₗ_apply,
    ← IsScalarTower.algebraMap_apply]
  exact hGg a

/-- Every element of `B⁺_max` has a multiple `r • x` in the image of `A_max`, for some `r ∈ S`
that is a nonzerodivisor on `B⁺_max`. -/
private theorem exists_smul_mem_range (x : BMaxPlus p A) :
    ∃ r : c.S, IsSMulRegular (BMaxPlus p A) r ∧
      r • x ∈ (algebraMap (AMax p A) (BMaxPlus p A)).range := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalizedModule.surj (.powers (p : c.S)) c.toBMaxPlusₗ x
  exact ⟨s, IsLocalizedModule.smul_injective c.toBMaxPlusₗ s, a, h.symm⟩

/-- **Membership in `S_B`.** An additive map of `B⁺_max` that keeps the image of `A_max` and sends
the image of `A_inf` into `S_B` takes all its values in `S_B`. -/
theorem map_mem_SB {T : BMaxPlus p A →+ BMaxPlus p A}
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))))
    (hT₀ : ∀ a : WittVector p (PreTilt A p),
      T (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) ∈ c.SB)
    (y : BMaxPlus p A) : T y ∈ c.SB := by
  refine Subalgebra.map_mem_lmulCentralizer_of_mapsTo_eq_zero c.S
    (A := (algebraMap (AMax p A) (BMaxPlus p A)).range) c.exists_smul_mem_range
    (fun G hG ↦ by rw [RingHom.coe_range]; exact hG) (by simpa only [RingHom.coe_range])
    (A₀ := Set.range (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)))
    (by rintro _ ⟨a, rfl⟩; exact hT₀ a) (fun H hH h₀ y ↦ ?_) y
  exact DFunLike.congr_fun (Completion.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero
    (by simpa only [RingHom.coe_range] using hH) fun a ↦ h₀ _ ⟨a, rfl⟩) y

/-- The extension of an `S`-linear endomorphism of `A_inf` is linear over `S_B`. -/
theorem extendToBMaxPlus_apply_mul_of_mem_SB (g : Module.End c.S (WittVector p (PreTilt A p)))
    {y : BMaxPlus p A} (hy : y ∈ c.SB) (x : BMaxPlus p A) :
    c.extendToBMaxPlus hpE g (y * x) = y * c.extendToBMaxPlus hpE g x :=
  c.mem_SB_iff.mp hy _ (c.extendToBMaxPlus_mapsTo hpE g) x

/-- An additive map of `B⁺_max` that keeps the image of `A_max`, composed with the extension of
`g`, takes its values in `S_B` when it sends the values of `g` into `S_B`. -/
theorem map_extendToBMaxPlus_mem_SB (T : BMaxPlus p A →+ BMaxPlus p A)
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))))
    {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, T (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (g a)) ∈ c.SB)
    (y : BMaxPlus p A) : T (c.extendToBMaxPlus hpE g y) ∈ c.SB :=
  c.map_mem_SB (T := T.comp (c.extendToBMaxPlus hpE g).toAddMonoidHom)
    (hT.comp (c.extendToBMaxPlus_mapsTo hpE g)) (fun a ↦ by simpa using hg a) y

/-- The extension of an `S`-linear endomorphism of `A_inf` with values in `S` takes its values in
`S_B`. -/
theorem extendToBMaxPlus_mem_SB {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, g a ∈ c.S) (y : BMaxPlus p A) : c.extendToBMaxPlus hpE g y ∈ c.SB :=
  c.map_extendToBMaxPlus_mem_SB hpE (AddMonoidHom.id _) (Set.mapsTo_id _)
    (fun a ↦ c.algebraMap_mem_SB (hg a)) y

include hpE in
/-- The image of `E` in `B⁺_max` is regular. -/
theorem isRegular_algebraMap_E :
    IsRegular (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.E) := by
  have h := Completion.algebraMap_sub_mem_nonZeroDivisors_localizationAway
    (ξ := ⟨c.E, c.fontaineTheta_E⟩) c.ker_fontaineTheta_eq_span_E hpE 0
  rw [mul_zero, sub_zero] at h
  exact isRegular_iff_mem_nonZeroDivisors.mpr h

/-- The image of `φ(E)` in `A_max` is `p` times a unit. -/
theorem associated_natCast_frobenius_E :
    Associated (p : AMax p A)
      (algebraMap (WittVector p (PreTilt A p)) (AMax p A) (WittVector.frobenius c.E)) := by
  have : IsAdicComplete (Ideal.span {(p : AMax p A)}) (AMax p A) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact c.isDistinguished_E.associated_natCast_map_frobenius _
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
    (Dvd.intro _ (Completion.natCast_mul_divP p _ ⟨c.E, c.fontaineTheta_E⟩))

/-- The image of `φ(E)` in `B⁺_max` is a unit. -/
theorem isUnit_algebraMap_frobenius_E :
    IsUnit (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (WittVector.frobenius c.E)) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p A) (BMaxPlus p A)]
  have : IsAdicComplete (Ideal.span {(p : AMax p A)}) (AMax p A) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact c.isDistinguished_E.isUnit_map_frobenius _ _
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
    (Dvd.intro _ (Completion.natCast_mul_divP p _ ⟨c.E, c.fontaineTheta_E⟩))
    (BMaxPlus.isUnit_natCast p A)

/-- The inverse of the image of `φ(E)` in `B⁺_max` lies in `S_B`. -/
theorem inv_frobenius_E_mem_SB :
    (↑c.isUnit_algebraMap_frobenius_E.unit⁻¹ : BMaxPlus p A) ∈ c.SB := by
  refine Subalgebra.inv_mem_lmulCentralizer c.S ?_
  rw [IsUnit.unit_spec]
  exact c.algebraMap_mem_SB (c.frobenius_mem_S c.E_mem_S)

/-- **Frobenius conjugates of an extension.** Every `S`-linear endomorphism `g` of `A_inf` has a
Frobenius conjugate `g' = φ⁻¹ g φ`, again `S`-linear, and the extensions `ĝ`, `ĝ'` of `g`, `g'` to
`B⁺_max` satisfy `φ ∘ ĝ' = ĝ ∘ φ`. -/
theorem exists_frobenius_extendToBMaxPlus_eq (g : Module.End c.S (WittVector p (PreTilt A p))) :
    ∃ g' : Module.End c.S (WittVector p (PreTilt A p)),
      (∀ a, frobeniusEquiv p (PreTilt A p) (g' a) = g (frobeniusEquiv p (PreTilt A p) a)) ∧
      ∀ y : BMaxPlus p A, BMaxPlus.frobenius p A (c.extendToBMaxPlus hpE g' y) =
        c.extendToBMaxPlus hpE g (BMaxPlus.frobenius p A y) := by
  let φ := frobeniusEquiv p (PreTilt A p)
  have hφ (s : c.S) (a : WittVector p (PreTilt A p)) : φ (s • a) = c.frobenius s • φ a := by
    rw [Subring.smul_def, Subring.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
      c.coe_frobenius_apply, WittVector.frobeniusEquiv_apply]
  let g' : Module.End c.S (WittVector p (PreTilt A p)) :=
    { toFun a := φ.symm (g (φ a))
      map_add' a b := by simp only [map_add]
      map_smul' s a := by
        rw [RingHom.id_apply, RingEquiv.symm_apply_eq, hφ, hφ, map_smul,
          RingEquiv.apply_symm_apply] }
  have hg' (a : WittVector p (PreTilt A p)) : φ (g' a) = g (φ a) := φ.apply_symm_apply _
  refine ⟨g', hg', fun y ↦ sub_eq_zero.mp ?_⟩
  -- the difference of the two sides is additive, keeps `A_max` and vanishes on `A_inf`
  let H : BMaxPlus p A →+ BMaxPlus p A := AddMonoidHom.mk'
    (fun y ↦ BMaxPlus.frobenius p A (c.extendToBMaxPlus hpE g' y) -
      c.extendToBMaxPlus hpE g (BMaxPlus.frobenius p A y)) fun y z ↦ by
        simp only [map_add, add_sub_add_comm]
  have hH (y : BMaxPlus p A) : H y = BMaxPlus.frobenius p A (c.extendToBMaxPlus hpE g' y) -
      c.extendToBMaxPlus hpE g (BMaxPlus.frobenius p A y) := rfl
  rw [← hH, Completion.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero (H := H) ?_ fun a ↦ ?_,
    _root_.zero_apply]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x₁, hx₁⟩ := c.extendToBMaxPlus_mapsTo hpE g' ⟨x, rfl⟩
    obtain ⟨x₂, hx₂⟩ := c.extendToBMaxPlus_mapsTo hpE g ⟨AMax.frobenius p A x, rfl⟩
    exact ⟨AMax.frobenius p A x₁ - x₂, by
      rw [hH, ← hx₁, BMaxPlus.frobenius_algebraMap, BMaxPlus.frobenius_algebraMap, ← hx₂,
        RingHom.map_sub]⟩
  · rw [hH, extendToBMaxPlus_apply, BMaxPlus.frobenius_algebraMap_wittVector,
      BMaxPlus.frobenius_algebraMap_wittVector, extendToBMaxPlus_apply, sub_eq_zero]
    exact congrArg _ (hg' a)

variable [IsDomain (PreTilt A p)]

/-- The extension to `B⁺_max` of the `i`-th coordinate of `c.adicBasis`, viewed in `A_inf`. -/
noncomputable def extendedCoord
    (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE)) :
    Module.End c.S (BMaxPlus p A) :=
  c.extendToBMaxPlus hpE
    (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis _).coord i)

/-- The extended coordinate is the extension of the coordinate. -/
theorem extendedCoord_def (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE)) :
    c.extendedCoord hpE i = c.extendToBMaxPlus hpE
      (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis _).coord i) :=
  (rfl)

/-- On the image of `A_inf`, the extended coordinate is the coordinate. -/
@[simp]
theorem extendedCoord_algebraMap
    (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE))
    (a : WittVector p (PreTilt A p)) :
    c.extendedCoord hpE i (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) ((c.adicBasis _).coord i a) := by
  simp only [extendedCoord, extendToBMaxPlus_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_ofSubsemiring_apply]

/-- The extended coordinates take their values in `S_B`. -/
theorem extendedCoord_mem_SB (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE))
    (y : BMaxPlus p A) : c.extendedCoord hpE i y ∈ c.SB :=
  c.extendToBMaxPlus_mem_SB hpE (fun a ↦ ((c.adicBasis _).coord i a).property) y

/-- The extended coordinates are linear over `S_B`. -/
theorem extendedCoord_mul_of_mem_SB
    (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE)) {y : BMaxPlus p A}
    (hy : y ∈ c.SB) (x : BMaxPlus p A) :
    c.extendedCoord hpE i (y * x) = y * c.extendedCoord hpE i x :=
  c.extendToBMaxPlus_apply_mul_of_mem_SB hpE _ hy x

/-- The extended coordinates keep the image of `A_max`. -/
theorem extendedCoord_mapsTo (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE)) :
    Set.MapsTo (c.extendedCoord hpE i) (Set.range (algebraMap (AMax p A) (BMaxPlus p A)))
      (Set.range (algebraMap (AMax p A) (BMaxPlus p A))) :=
  c.extendToBMaxPlus_mapsTo hpE _

/-- The extended coordinate at `c.oneIndex` fixes `S_B` pointwise. -/
theorem extendedCoord_oneIndex_eq_self {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    c.extendedCoord hpE (c.oneIndex _) y = y := by
  have hϖ := c.uniformizer_ne_zero_of_isWeaklyRegular hpE
  have h₀ : (c.adicBasis hϖ).coord (c.oneIndex hϖ) 1 = 1 := by
    rw [← c.coord₀_def]
    simpa only [OneMemClass.coe_one] using c.coord₀_coe hϖ 1
  have h₁ : c.extendedCoord hpE (c.oneIndex _) 1 = 1 := by
    simpa only [map_one, h₀, OneMemClass.coe_one] using
      c.extendedCoord_algebraMap hpE (c.oneIndex _) 1
  exact Subalgebra.apply_eq_self_of_mem_lmulCentralizer c.S hy
    (c.extendedCoord_mapsTo hpE _) h₁

include hpE in
/-- The Frobenius of `B⁺_max` maps `S_B` into itself. -/
theorem frobenius_mem_SB {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    BMaxPlus.frobenius p A y ∈ c.SB := by
  have hϖ := c.uniformizer_ne_zero_of_isWeaklyRegular hpE
  rw [← c.extendedCoord_oneIndex_eq_self hpE hy]
  refine c.map_extendToBMaxPlus_mem_SB hpE
    (BMaxPlus.frobenius p A : BMaxPlus p A →+* BMaxPlus p A).toAddMonoidHom ?_ (fun a ↦ ?_) y
  · rintro _ ⟨x, rfl⟩
    exact ⟨AMax.frobenius p A x, (BMaxPlus.frobenius_algebraMap p x).symm⟩
  · have h := c.algebraMap_mem_SB
      (c.frobenius_mem_S ((c.adicBasis hϖ).coord (c.oneIndex hϖ) a).property)
    rw [← BMaxPlus.frobenius_algebraMap_wittVector] at h
    exact h

/-- The image of `A_max` in `B⁺_max`, as a module over `A_inf`. -/
private noncomputable def aMaxRange (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A] :
    Submodule (WittVector p (PreTilt A p)) (BMaxPlus p A) :=
  LinearMap.range (IsScalarTower.toAlgHom (WittVector p (PreTilt A p)) (AMax p A)
    (BMaxPlus p A)).toLinearMap

omit [IsDomain (PreTilt A p)] in
private theorem mem_aMaxRange {y : BMaxPlus p A} :
    y ∈ aMaxRange p A ↔ y ∈ Set.range (algebraMap (AMax p A) (BMaxPlus p A)) := by
  simp only [aMaxRange, LinearMap.mem_range, AlgHom.toLinearMap_apply,
    IsScalarTower.toAlgHom_apply, Set.mem_range]

omit [IsDomain (PreTilt A p)] in
private theorem natCast_pow_smul_eq (n : ℕ) (y : BMaxPlus p A) :
    (p : c.S) ^ n • y = (p : BMaxPlus p A) ^ n * y := by
  rw [Algebra.smul_def, map_pow, map_natCast]

omit [IsDomain (PreTilt A p)] in
/-- Every element of `B⁺_max` is approximated by `A_inf`, up to a power of `p`. -/
private theorem exists_natCast_pow_smul_eq_add (y : BMaxPlus p A) (m : ℕ) :
    ∃ (k : ℕ) (a : WittVector p (PreTilt A p)), ∃ w ∈ aMaxRange p A, (p : c.S) ^ k • y =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a + (p : c.S) ^ (k + m) • w := by
  obtain ⟨k, a, w, hy⟩ := Completion.exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul m y
  refine ⟨k, a, _, mem_aMaxRange.mpr ⟨w, rfl⟩, ?_⟩
  rw [natCast_pow_smul_eq, natCast_pow_smul_eq, hy]

include hpE in
/-- A power of the maximal ideal of `S` maps `A_inf` into `p ^ n A_max`. -/
private theorem exists_algebraMap_eq_natCast_pow_smul (n : ℕ) :
    ∃ N : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal c.S ^ N •
      (⊤ : Submodule c.S (WittVector p (PreTilt A p))), ∃ b ∈ aMaxRange p A,
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a = (p : c.S) ^ n • b := by
  obtain ⟨N, hN⟩ := c.exists_maximalIdeal_pow_le n
  refine ⟨N, fun a ha ↦ ?_⟩
  obtain ⟨x, hx⟩ := (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hpE n a).mpr
    (Submodule.smul_mono_left hN ha)
  refine ⟨_, mem_aMaxRange.mpr ⟨x, rfl⟩, ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (AMax p A) (BMaxPlus p A), ← toAMaxₗ_apply, hx,
    ← toBMaxPlusₗ_apply, map_smul, toBMaxPlusₗ_apply]

/-- **Expansion in the extended coordinates.** For every `y ∈ B⁺_max` and `m`, for all large
enough finite sets `F` of indices, `y - ∑ i ∈ F, b i * extendedCoord i y` is `p ^ m` times an
element of the image of `A_max`. -/
theorem eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul (y : BMaxPlus p A) (m : ℕ) :
    ∀ᶠ F : Finset (c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE))
        in Filter.atTop, ∃ w : AMax p A,
      y - ∑ i ∈ F,
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) ((c.adicBasis _).b i) *
          c.extendedCoord hpE i y =
          (p : BMaxPlus p A) ^ m * algebraMap (AMax p A) (BMaxPlus p A) w := by
  filter_upwards [(c.adicBasis _).eventually_sub_sum_extendedCoord_mem
    (IsLocalizedModule.smul_injective c.toBMaxPlusₗ ⟨(p : c.S), Submonoid.mem_powers _⟩)
    (fun i a ↦ (c.extendedCoord_algebraMap hpE i a).trans (c.algebraMap_S_eq _).symm)
    (fun i _ hw ↦ c.extendedCoord_mapsTo hpE i hw) (c.exists_algebraMap_eq_natCast_pow_smul hpE)
    (c.exists_natCast_pow_smul_eq_add y m)] with F hF
  obtain ⟨v, hv, hF⟩ := hF
  obtain ⟨w, hw⟩ := mem_aMaxRange.mp hv
  refine ⟨w, ?_⟩
  simpa only [Algebra.smul_def, hw, map_pow, map_natCast] using hF

/-- The extended coordinates of a chart separate the elements of `B⁺_max`. -/
theorem eq_zero_of_forall_extendedCoord_eq_zero {y : BMaxPlus p A}
    (h : ∀ i, c.extendedCoord hpE i y = 0) : y = 0 := by
  have : IsHausdorff (Ideal.span {(p : c.S)}) (aMaxRange p A) := by
    have := c.isAdicComplete_aMax
    exact .of_injective _ ((LinearEquiv.ofInjective (IsScalarTower.toAlgHom
      (WittVector p (PreTilt A p)) (AMax p A) (BMaxPlus p A)).toLinearMap
        (Completion.algebraMap_localizationAway_injective p _)).symm.restrictScalars
          c.S).toLinearMap (LinearEquiv.injective _)
  exact (c.adicBasis _).eq_zero_of_forall_extendedCoord_eq_zero
    (IsLocalizedModule.smul_injective c.toBMaxPlusₗ ⟨(p : c.S), Submonoid.mem_powers _⟩)
    (fun i a ↦ (c.extendedCoord_algebraMap hpE i a).trans (c.algebraMap_S_eq _).symm)
    (fun i _ hw ↦ c.extendedCoord_mapsTo hpE i hw) (c.exists_algebraMap_eq_natCast_pow_smul hpE)
    (c.exists_natCast_pow_smul_eq_add y) h

/-- Let `ν ∈ S` divide `E - p b`. For `y ∈ A_max`, `M : ℕ` and every index `i`, the extended
coordinate at `i` satisfies `p ^ M * extendedCoord i y = s + ν ^ M * w` with `s ∈ S` and
`w ∈ S_B`. -/
theorem exists_natCast_pow_mul_extendedCoord_eq_add
    (i : c.adicBasisIndex (c.uniformizer_ne_zero_of_isWeaklyRegular hpE))
    (ν : c.S)
    {b : WittVector p (PreTilt A p)} (hν : (ν : WittVector p (PreTilt A p)) ∣ c.E - p * b)
    (y : AMax p A) (M : ℕ) :
    ∃ s : c.S, ∃ w ∈ c.SB, (p : BMaxPlus p A) ^ M *
        c.extendedCoord hpE i (algebraMap (AMax p A) (BMaxPlus p A) y) =
      algebraMap c.S (BMaxPlus p A) s + algebraMap c.S (BMaxPlus p A) ν ^ M * w := by
  obtain ⟨a, x, hb⟩ := Completion.exists_natCast_pow_mul_eq_algebraMap_add
    (ξ := ⟨c.E, c.fontaineTheta_E⟩) c.ker_fontaineTheta_eq_span_E hν M y
  refine ⟨(c.adicBasis _).coord i a,
    c.extendedCoord hpE i (algebraMap (AMax p A) (BMaxPlus p A) x),
    c.extendedCoord_mem_SB hpE _ _, ?_⟩
  have h := congrArg (algebraMap (AMax p A) (BMaxPlus p A)) hb
  rw [RingHom.map_mul, RingHom.map_pow, map_natCast, RingHom.map_add, RingHom.map_mul,
    RingHom.map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
  rw [← c.extendedCoord_mul_of_mem_SB hpE _ (pow_mem (natCast_mem _ p) M), h, map_add,
    c.extendedCoord_algebraMap, ← c.algebraMap_S_eq ν,
    c.extendedCoord_mul_of_mem_SB hpE _ (pow_mem (c.SB.algebraMap_mem ν) M)]
  simp only [algebraMap_S_eq]

include hpE in
/-- Let `δ ∈ S` divide `E - p b` for some `b ∈ A_inf`. For every `y ∈ S_B` and all large enough
`m`, there are `s ∈ S` and `w ∈ S_B` with `p ^ m * y = s + δ * w`. -/
theorem eventually_exists_natCast_pow_mul_eq_add_mul {δ b : WittVector p (PreTilt A p)}
    (hδ : δ ∈ c.S) (hδξ : δ ∣ c.E - p * b) {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ s ∈ c.S, ∃ w ∈ c.SB, (p : BMaxPlus p A) ^ m * y =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) s +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) δ * w := by
  obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p A)) y
  filter_upwards [Filter.Ioi_mem_atTop k] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨s, w, hw, h⟩ := c.exists_natCast_pow_mul_extendedCoord_eq_add hpE (c.oneIndex _)
    ⟨δ, hδ⟩ hδξ ((p : AMax p A) ^ n * a) 1
  refine ⟨s, s.property, w, hw, ?_⟩
  have hya : algebraMap (AMax p A) (BMaxPlus p A) ((p : AMax p A) ^ n * a) =
      (p : BMaxPlus p A) ^ (n + k) * y := by
    dsimp only at ha
    rw [map_mul, ← ha, map_pow, map_pow, map_natCast]
    ring
  rw [hya, c.extendedCoord_mul_of_mem_SB hpE _ (pow_mem (natCast_mem _ p) (n + k)),
    c.extendedCoord_oneIndex_eq_self hpE hy, algebraMap_S_eq, algebraMap_S_eq] at h
  linear_combination h

include hpE in
/-- For every `y ∈ S_B` and all large enough `m`, there are `w` in the Witt vectors of the constants
of the chart and `x ∈ S_B` with `p ^ m * y = w + z * x`. -/
theorem eventually_exists_natCast_pow_mul_eq_add_z_mul {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      ∃ x ∈ c.SB, (p : BMaxPlus p A) ^ m * y =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.z * x := by
  have hb : c.z ∣ c.E - p * 1 := by simpa using c.z_dvd_E_sub_p
  filter_upwards [c.eventually_exists_natCast_pow_mul_eq_add_mul hpE c.z_mem_S hb hy]
    with m hm
  obtain ⟨s, hs, x, hx, h⟩ := hm
  obtain ⟨w, t, ht, hst⟩ := c.exists_eq_const_add_z_mul hs
  refine ⟨w, algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) t + x,
    add_mem (c.algebraMap_mem_SB ht) hx, ?_⟩
  rw [h, hst, map_add, map_mul]
  ring

include hpE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf`, and
let `δ ∈ S` divide `E - p b` for some `b ∈ A_inf` and divide `σW s - s` for every `s ∈ S`. Then
`δ` divides `σ y - y` for every `y ∈ S_B`. -/
theorem algebraMap_dvd_map_sub {σ : BMaxPlus p A →+* BMaxPlus p A}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (σW a))
    {δ b : WittVector p (PreTilt A p)} (hδ : δ ∈ c.S) (hδξ : δ ∣ c.E - p * b)
    (hS : ∀ s ∈ c.S, δ ∣ σW s - s) {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) δ ∣ σ y - y := by
  -- write `p ^ m y = s + δ w` with `s ∈ S` and `w ∈ S_B`, and apply `σ`
  obtain ⟨m, s, hs, w, -, h⟩ :=
    (c.eventually_exists_natCast_pow_mul_eq_add_mul hpE hδ hδξ hy).exists
  refine dvd_map_sub_of_unit_mul_sub (w := algebraMap _ _ s) ?_
    ((BMaxPlus.isUnit_natCast p A).pow m) (by simp) ?_ ⟨w, by rw [h]; ring⟩
  · rw [hσ]
    exact map_dvd _ (dvd_sub_self_right.mp (hS δ hδ))
  · rw [hσ, ← map_sub]
    exact map_dvd _ (hS s hs)

include hpE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf` that
fixes the Witt vectors of the constants of the chart and with `z ∣ σW z` (for instance a Galois
automorphism that fixes the constants of the chart). Then `z` divides `σ y - y` for every
`y ∈ S_B`. -/
theorem z_dvd_map_sub {σ : BMaxPlus p A →+* BMaxPlus p A}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (σW a))
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hz : c.z ∣ σW c.z) {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.z ∣ σ y - y := by
  have hb : c.z ∣ c.E - p * 1 := by simpa using c.z_dvd_E_sub_p
  exact c.algebraMap_dvd_map_sub hpE hσ c.z_mem_S hb
    (fun s hs ↦ c.dvd_map_sub σW hconst (dvd_sub_self_right.mpr hz) hs) hy

include hpE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf` that
moves every `s ∈ S` by a multiple of `E`. Then `E` divides `σ y - y` for every `y ∈ S_B`. -/
theorem algebraMap_E_dvd_map_sub {σ : BMaxPlus p A →+* BMaxPlus p A}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (σW a))
    (hS : ∀ s ∈ c.S, c.E ∣ σW s - s) {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.E ∣ σ y - y :=
  c.algebraMap_dvd_map_sub hpE hσ c.E_mem_S (b := 0) (by simp) hS hy

include hpE in
/-- Let `xi p ε` generate the kernel of `θ`, and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that moves every `s ∈ S` by a multiple of `E`. Let
`ν ∈ A_inf` divide every `a` with `θ (φ ^ (m + 1) a) = 0` for all `m`. If `σ y - y = z b` with
`y ∈ S_B`, then `ν ∣ b` in `B⁺_max`. -/
theorem dvd_of_map_sub_eq_z_mul
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hS : ∀ s ∈ c.S, c.E ∣ σW s - s) {σ : BMaxPlus p A →+* BMaxPlus p A}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (σW a))
    {ε : PreTilt A p} (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε})
    {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p (WittVector.frobenius^[m + 1] a) = 0) → ν ∣ a)
    (hφ : Function.Commute (BMaxPlus.frobenius p A) σ) {y : BMaxPlus p A} (hy : y ∈ c.SB)
    {b : BMaxPlus p A}
    (hb : σ y - y = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) c.z * b) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) ν ∣ b := by
  -- test `ν ∣ b` by `g ∘ φ ^ (m + 1)`, for the extension `g : B⁺_max → A[1/p]` of `θ` through
  -- `B_dR⁺`: `φ ^ (m + 1) (σ y - y)` is a multiple of `E`
  let g : BMaxPlus p A →+* Localization.Away (p : A) := (fontaineThetaBDeRhamPlus A p).comp
    (BMaxPlus.toBDeRhamPlus p ⟨c.E, c.ker_fontaineTheta_eq_span_E, hpE⟩ : BMaxPlus p A →+* _)
  have hg (w : WittVector p (PreTilt A p)) : g (algebraMap _ (BMaxPlus p A) w) =
      algebraMap A (Localization.Away (p : A)) (fontaineTheta A p w) := by
    simp [g]
  refine BMaxPlus.dvd_of_forall_map_iterate_frobenius_eq_zero p g (fun w ↦ by
    rw [hg, algebraMap_fontaineTheta_eq_zero_iff c.ker_fontaineTheta_eq_span_E hpE]) hker
    (s := fun m ↦ m + 1) hν fun m ↦ ?_
  have hy' : (BMaxPlus.frobenius p A)^[m + 1] y ∈ c.SB :=
    Set.MapsTo.iterate (fun _ ↦ c.frobenius_mem_SB hpE) _ hy
  obtain ⟨u, hu⟩ := c.algebraMap_E_dvd_map_sub hpE hσ hS hy'
  have h1 := congrArg (BMaxPlus.frobenius p A)^[m + 1] hb
  rw [iterate_map_sub, hφ.iterate_left (m + 1) y, hu, iterate_map_mul,
    BMaxPlus.iterate_frobenius_algebraMap_wittVector] at h1
  have hz := c.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z (m + 1)
  simp only [WittVector.frobeniusEquiv_apply] at hz
  have h2 := congrArg g h1
  simp only [map_mul, hg, c.fontaineTheta_E, map_zero, zero_mul] at h2
  exact hz.mul_right_eq_zero.mp h2.symm

include hpE in
/-- Let `xi p ε` generate the kernel of `θ`, and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that fixes the constants of the chart and satisfies
`E ∣ σW z - z` and `z ∣ σW z`. Let `ν ∈ A_inf` divide every `a` with `θ (φ ^ (m + 1) a) = 0` for all
`m`. Then `z ν ∣ σ y - y` for every `y ∈ S_B`.
-/
theorem z_mul_dvd_map_sub
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    {σ : BMaxPlus p A →+* BMaxPlus p A}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (σW a))
    {ε : PreTilt A p} (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε})
    {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p (WittVector.frobenius^[m + 1] a) = 0) → ν ∣ a)
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hEz : c.E ∣ σW c.z - c.z) (hz : c.z ∣ σW c.z)
    (hφ : Function.Commute (BMaxPlus.frobenius p A) σ) {y : BMaxPlus p A} (hy : y ∈ c.SB) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p A) (c.z * ν) ∣ σ y - y := by
  obtain ⟨b, hb⟩ := c.z_dvd_map_sub hpE hσ hconst hz hy
  obtain ⟨d, rfl⟩ := c.dvd_of_map_sub_eq_z_mul hpE
    (fun s hs ↦ c.dvd_map_sub σW hconst hEz hs) hσ hker hν hφ hy hb
  exact ⟨d, by rw [hb, map_mul]; ring⟩

end TauCeti.Perfectoid.Chart
