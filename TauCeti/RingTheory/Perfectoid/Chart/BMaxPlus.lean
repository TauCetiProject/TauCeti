/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.AdicBasis
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.AMax.Contraction
public import TauCeti.RingTheory.AdicCompletion.SaturatedExtension.Endomorphism
public import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.ActionCongruence
import TauCeti.RingTheory.Perfectoid.Chart.Invariance
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta
import TauCeti.RingTheory.Perfectoid.AMax.Theta
import TauCeti.RingTheory.WittVector.Primitive.FrobeniusUnits

/-!
# Extension of `S`-linear maps of `A_inf` to `B⁺_max`, and the ring `S_B` of a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`) with ring `S = c.S`,
`z = c.z` and `E = c.E`, and let `ε ∈ A♭`, with `ξ = xi p ε`, `A_max = AMax p ε` and
`B⁺_max = BMaxPlus p ε`. Suppose that `ξ` is regular modulo `p` and that `E` is a unit multiple of
`ξ`; both hold for `A = O_C` and `ε` a compatible system of primitive `p`-power roots of unity
(`PreTilt.isSMulRegular_xi_of_untilt_ne_one`, `TauCeti.Perfectoid.Chart.associated_E_xi`).

Then `p ^ n` divides `a ∈ A_inf` in `A_max` exactly when `a ∈ (p, E) ^ n A_inf`, and every element
of `A_max` is congruent modulo `p` to an element with a `p`-power multiple in `A_inf`
(`AMax.exists_algebraMap_eq_natCast_pow_mul_sub`). By the
extension principle `IsLocalizedModule.extendEnd`, every `S`-linear endomorphism of `A_inf` extends
uniquely to an `S`-linear endomorphism of `B⁺_max` that keeps the image of `A_max`. The ring `S_B`
is the set of `y ∈ B⁺_max` whose multiplication commutes with every `S`-linear endomorphism of
`B⁺_max` keeping the image of `A_max` (`Subalgebra.lmulCentralizer`). An additive map that keeps the
image of `A_max` and sends `A_inf` into `S_B` takes all its values in `S_B`, because an additive
map of `B⁺_max` that keeps the image of `A_max` and kills `A_inf` is zero
(`TauCeti.Perfectoid.BMaxPlus.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero`); this gives
that the extended coordinates of `c.adicBasis` take their values in `S_B`, and that Frobenius maps
`S_B` into itself. `S_B` is closed under inverses of units of `B⁺_max`, so it contains `1/p` and
`1/φ(E)`, as `φ(E)` is `p` times a unit of `A_max`
(`WittVector.IsDistinguished.associated_natCast_map_frobenius`, `E` being distinguished).

## Main definitions

* `TauCeti.Perfectoid.Chart.extendToBMaxPlus`: the extension of `S`-linear endomorphisms of `A_inf`
  to `B⁺_max`, an `S`-algebra homomorphism.
* `TauCeti.Perfectoid.Chart.SB`: the ring `S_B` of the chart.
* `TauCeti.Perfectoid.Chart.extendedCoord`: the extension of the `i`-th coordinate of
  `c.adicBasis`.

## Main results

* `TauCeti.Perfectoid.Chart.exists_toAMaxₗ_eq_natCast_pow_smul_iff`: `p ^ n` divides `a` in
  `A_max` if and only if `a ∈ (p, E) ^ n • ⊤`.
* `TauCeti.Perfectoid.Chart.eq_extendToBMaxPlus`: uniqueness of the extension.
* `TauCeti.Perfectoid.Chart.mem_SB_iff`: the defining property of `S_B`.
* `TauCeti.Perfectoid.Chart.frobenius_algebraMap_S`,
  `TauCeti.Perfectoid.Chart.iterate_frobenius_algebraMap_S`,
  `TauCeti.Perfectoid.Chart.iterate_frobenius_algebraMap_z`: the Frobenius of `B⁺_max` restricts
  on `S` to the Frobenius of the chart, and `φ ^ l (z) = z ^ (p ^ l)`.
* `TauCeti.Perfectoid.Chart.map_iterate_frobenius_eq_of_natCast_pow_mul_eq`: a ring endomorphism
  of `B⁺_max` fixing the constants of the chart fixes `φ ^ k (y)` when `p ^ m y` is a constant.
* `TauCeti.Perfectoid.Chart.map_mem_SB`: the criterion for taking values in `S_B`.
* `TauCeti.Perfectoid.Chart.extendToBMaxPlus_apply_mul_of_mem_SB`: the extensions are
  `S_B`-linear.
* `TauCeti.Perfectoid.Chart.isRegular_algebraMap_E`: the image of `E` in `B⁺_max` is regular.
* `TauCeti.Perfectoid.Chart.exists_frobenius_extendToBMaxPlus_eq`: the extension of
  `φ⁻¹ g φ` is the Frobenius conjugate of the extension of `g`.
* `TauCeti.Perfectoid.Chart.extendedCoord_oneIndex_eq_self`: the extended retraction onto `S` is
  the identity on `S_B`.
* `TauCeti.Perfectoid.Chart.adjoin_E_div_p_le_SB`, `TauCeti.Perfectoid.Chart.inv_natCast_mem_SB`,
  `TauCeti.Perfectoid.Chart.inv_frobenius_E_mem_SB`, `TauCeti.Perfectoid.Chart.frobenius_mem_SB`:
  `S[E/p] ⊆ S_B`, `1/p ∈ S_B`, `1/φ(E) ∈ S_B` and `φ(S_B) ⊆ S_B`.
* `TauCeti.Perfectoid.Chart.algebraMap_padic_mem_SB`: `ℚ_p ⊆ S_B`.
* `TauCeti.Perfectoid.Chart.eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul`: expansion
  of `B⁺_max` in the extended coordinates, modulo `p ^ m A_max`.
* `TauCeti.Perfectoid.Chart.eq_zero_of_forall_extendedCoord_eq_zero`: the extended coordinates
  separate the elements of `B⁺_max`.
* `TauCeti.Perfectoid.Chart.eventually_exists_natCast_pow_mul_eq_add_mul`: `p ^ m y = s + δ w`
  with `s ∈ S` and `w ∈ S_B`, for `δ ∈ S` dividing `ξ - p b`.
* `TauCeti.Perfectoid.Chart.eventually_exists_natCast_pow_mul_eq_add_z_mul`: `p ^ m y = w + z x`
  with `w` a constant of the chart and `x ∈ S_B`, for `y ∈ S_B`.
* `TauCeti.Perfectoid.Chart.algebraMap_dvd_map_sub`: `δ ∣ σ y - y` for `y ∈ S_B`, `δ ∈ S` dividing
  `ξ - p b`, and `σ` induced by an endomorphism of `A_inf` moving `S` by multiples of `δ`.
* `TauCeti.Perfectoid.Chart.z_dvd_map_sub`: `z ∣ σ y - y` for `y ∈ S_B` and `σ` induced by an
  endomorphism of `A_inf` fixing the constants with `z ∣ σ z`, such as a Galois automorphism that
  fixes the constants of the chart.
* `TauCeti.Perfectoid.Chart.algebraMap_E_dvd_map_sub`: `E ∣ σ y - y` for `y ∈ S_B` and `σ` induced
  by an endomorphism of `A_inf` moving `S` by multiples of `E`.
* `TauCeti.Perfectoid.Chart.dvd_of_map_sub_eq_z_mul`,
  `TauCeti.Perfectoid.Chart.z_mul_dvd_map_sub`: if moreover `σ` commutes with the Frobenius and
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
chart over any `p`-adically complete ring `A` with the conditions on `ε` above. The extension is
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

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f) (ε : PreTilt A p)

/-- The map `A_inf → A_max`, as a linear map over the ring `S` of the chart. -/
noncomputable def toAMaxₗ : WittVector p (PreTilt A p) →ₗ[c.S] AMax p ε :=
  (Algebra.linearMap (WittVector p (PreTilt A p)) (AMax p ε)).restrictScalars c.S

/-- `c.toAMaxₗ ε` is the algebra map `A_inf → A_max`. -/
@[simp]
theorem toAMaxₗ_apply (a : WittVector p (PreTilt A p)) :
    c.toAMaxₗ ε a = algebraMap (WittVector p (PreTilt A p)) (AMax p ε) a :=
  (rfl)

/-- `A_max` is `p`-adically complete as a module over the ring of the chart. -/
theorem isAdicComplete_aMax : IsAdicComplete (Ideal.span {(p : c.S)}) (AMax p ε) := by
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact (IsAdicComplete.span_natCast_iff (R := c.S) (S := AMax p ε) (M := AMax p ε) p).mpr this

/-- `p` is a nonzerodivisor on `A_max`, as an element of the ring of the chart. -/
theorem isSMulRegular_aMax : IsSMulRegular (AMax p ε) (p : c.S) := by
  intro x y h
  simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
  exact AMax.isSMulRegular_natCast p ε h

/-- Every element of `A_max` is congruent modulo `p` to an element with a `p`-power multiple in the
image of `A_inf`. -/
theorem exists_toAMaxₗ_eq_natCast_pow_smul_sub (y : AMax p ε) :
    ∃ (d : ℕ) (a : WittVector p (PreTilt A p)) (w : AMax p ε),
      c.toAMaxₗ ε a = (p : c.S) ^ d • (y - (p : c.S) • w) := by
  obtain ⟨d, a, w, h⟩ := AMax.exists_algebraMap_eq_natCast_pow_mul_sub p ε 1 y
  exact ⟨d, a, w, by simpa [Algebra.smul_def] using h⟩

variable {ε} in
/-- If `ξ` is regular modulo `p` and `E` is a unit multiple of `ξ`, then `p ^ n` divides `a ∈ A_inf`
in `A_max` if and only if `a ∈ (p, E) ^ n A_inf`. -/
theorem exists_toAMaxₗ_eq_natCast_pow_smul_iff
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε)) (hE : Associated c.E (xi p ε)) (n : ℕ) (a : WittVector p (PreTilt A p)) :
    (∃ x : AMax p ε, c.toAMaxₗ ε a = (p : c.S) ^ n • x) ↔
      a ∈ (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩} ^ n • ⊤ :
        Submodule c.S (WittVector p (PreTilt A p))) := by
  have hspan : (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩}).map
      (algebraMap c.S (WittVector p (PreTilt A p))) =
        Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, Algebra.algebraMap_ofSubsemiring_apply]
    exact c.span_natCast_E_eq hE
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, hspan,
    ← AMax.natCast_pow_dvd_algebraMap_iff p ε hξ, toAMaxₗ_apply]
  simp [dvd_iff_exists_eq_mul_right, Algebra.smul_def, mul_comm]

/-- The map `A_max → B⁺_max`, as a linear map over the ring of the chart. -/
noncomputable def toBMaxPlusₗ : AMax p ε →ₗ[c.S] BMaxPlus p ε :=
  (IsScalarTower.toAlgHom c.S (AMax p ε) (BMaxPlus p ε)).toLinearMap

/-- `c.toBMaxPlusₗ ε` is the algebra map `A_max → B⁺_max`. -/
@[simp]
theorem toBMaxPlusₗ_apply (y : AMax p ε) :
    c.toBMaxPlusₗ ε y = algebraMap (AMax p ε) (BMaxPlus p ε) y :=
  (rfl)

/-- `B⁺_max` is the localization of `A_max` at the powers of `p`, as a module over `S`. -/
instance isLocalizedModule_toBMaxPlusₗ :
    IsLocalizedModule (Submonoid.powers (p : c.S)) (c.toBMaxPlusₗ ε) :=
  BMaxPlus.isLocalizedModule_toAlgHom p ε c.S

variable {ε}
variable (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸
    Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε))

/-- Every `S`-linear endomorphism of `A_inf` extends uniquely to an `S`-linear endomorphism of
`B⁺_max` that keeps the image of `A_max`; this is the extension, as an `S`-algebra homomorphism. -/
noncomputable def extendToBMaxPlus :
    Module.End c.S (WittVector p (PreTilt A p)) →ₐ[c.S] Module.End c.S (BMaxPlus p ε) :=
  have := c.isAdicComplete_aMax ε
  IsLocalizedModule.extendEnd (c.toBMaxPlusₗ ε) (c.isSMulRegular_aMax ε)
    (c.exists_toAMaxₗ_eq_natCast_pow_smul_sub ε) (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hξ hE)

/-- The extension of `g` agrees with `g` on the image of `A_inf`. -/
@[simp]
theorem extendToBMaxPlus_apply (g : Module.End c.S (WittVector p (PreTilt A p)))
    (a : WittVector p (PreTilt A p)) :
    c.extendToBMaxPlus hξ hE g (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (g a) := by
  have := c.isAdicComplete_aMax ε
  rw [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p ε) (BMaxPlus p ε),
    IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p ε) (BMaxPlus p ε),
    ← toAMaxₗ_apply, ← toAMaxₗ_apply, ← toBMaxPlusₗ_apply, ← toBMaxPlusₗ_apply]
  exact IsLocalizedModule.extendEnd_apply _ _ _ _ g a

/-- The extension of `g` keeps the image of `A_max`. -/
theorem extendToBMaxPlus_mapsTo (g : Module.End c.S (WittVector p (PreTilt A p))) :
    Set.MapsTo (c.extendToBMaxPlus hξ hE g) (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))) := by
  have := c.isAdicComplete_aMax ε
  exact IsLocalizedModule.extendEnd_mapsTo_range _ _ _ _ g

variable (ε) in
/-- The `S`-linear endomorphisms of `B⁺_max` that keep the image of `A_max`. -/
noncomputable def endsKeepingAMax : Set (Module.End c.S (BMaxPlus p ε)) :=
  {G | Set.MapsTo G (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
    (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))}

variable (ε) in
/-- The ring `S_B` of the chart: the elements of `B⁺_max` whose multiplication commutes with every
`S`-linear endomorphism of `B⁺_max` that keeps the image of `A_max`. -/
noncomputable def SB : Subalgebra c.S (BMaxPlus p ε) :=
  Subalgebra.lmulCentralizer c.S (c.endsKeepingAMax ε)

variable (ε) in
/-- `S_B` is the commutant of multiplication with the endomorphisms keeping the image of `A_max`. -/
theorem SB_def : c.SB ε = Subalgebra.lmulCentralizer c.S (c.endsKeepingAMax ε) :=
  (rfl)

/-- Membership in `c.endsKeepingAMax ε` is keeping the image of `A_max`. -/
theorem mem_endsKeepingAMax_iff {G : Module.End c.S (BMaxPlus p ε)} :
    G ∈ c.endsKeepingAMax ε ↔ Set.MapsTo G (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))) :=
  Iff.rfl

/-- An element `y` lies in `S_B` if and only if `G (y * x) = y * G x` for every `S`-linear
endomorphism `G` of `B⁺_max` that keeps the image of `A_max` and every `x`. -/
theorem mem_SB_iff {y : BMaxPlus p ε} :
    y ∈ c.SB ε ↔ ∀ G : Module.End c.S (BMaxPlus p ε),
      Set.MapsTo G (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
        (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))) → ∀ x, G (y * x) = y * G x :=
  Subalgebra.mem_lmulCentralizer_iff c.S

variable (ε) in
/-- The algebra map from the ring of the chart to `B⁺_max` is the one from `A_inf`. -/
theorem algebraMap_S_eq (s : c.S) :
    algebraMap c.S (BMaxPlus p ε) s =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (s : WittVector p (PreTilt A p)) := by
  rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
    Algebra.algebraMap_ofSubsemiring_apply]

variable (ε) in
/-- The Frobenius of `B⁺_max` restricts on `S` to the Frobenius of the chart. -/
@[simp]
theorem frobenius_algebraMap_S (s : c.S) :
    BMaxPlus.frobenius p ε (algebraMap c.S (BMaxPlus p ε) s) =
      algebraMap c.S (BMaxPlus p ε) (c.frobenius s) := by
  rw [algebraMap_S_eq, algebraMap_S_eq, BMaxPlus.frobenius_algebraMap_wittVector,
    c.coe_frobenius_apply, WittVector.frobeniusEquiv_apply]

variable (ε) in
/-- The iterates of the Frobenius of `B⁺_max` restrict on `S` to those of the Frobenius of the
chart. -/
@[simp]
theorem iterate_frobenius_algebraMap_S (l : ℕ) (s : c.S) :
    (BMaxPlus.frobenius p ε)^[l] (algebraMap c.S (BMaxPlus p ε) s) =
      algebraMap c.S (BMaxPlus p ε) (c.frobenius^[l] s) :=
  ((Function.Semiconj.iterate_right (fun s ↦ (c.frobenius_algebraMap_S ε s).symm) l) s).symm

variable (ε) in
/-- In `B⁺_max`, `φ ^ l (z) = z ^ (p ^ l)`. -/
theorem iterate_frobenius_algebraMap_z (l : ℕ) :
    (BMaxPlus.frobenius p ε)^[l] (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ^ p ^ l := by
  have h := c.iterate_frobenius_algebraMap_S ε l ⟨c.z, c.z_mem_S⟩
  rwa [c.frobenius_iterate_z, map_pow, algebraMap_S_eq] at h

omit [IsAdicComplete (Ideal.span {(p : A)}) A] in
/-- Let `p ^ m y` be the image in `B⁺_max` of the Witt vector of a constant of the chart. Then every
ring endomorphism of `B⁺_max` fixing these images fixes each `φ ^ k (y)`. -/
theorem map_iterate_frobenius_eq_of_natCast_pow_mul_eq {y : BMaxPlus p ε} {m : ℕ}
    {w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)}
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

variable (ε) in
/-- The image in `B⁺_max` of an element of the ring of the chart lies in `S_B`. -/
theorem algebraMap_mem_SB {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) s ∈ c.SB ε := by
  have h := (c.SB ε).algebraMap_mem (⟨s, hs⟩ : c.S)
  rwa [algebraMap_S_eq] at h

variable (ε) in
/-- The inverse of `p` in `B⁺_max` lies in `S_B`. -/
theorem inv_natCast_mem_SB :
    (((BMaxPlus.isUnit_natCast p ε).unit⁻¹ : (BMaxPlus p ε)ˣ) : BMaxPlus p ε) ∈ c.SB ε :=
  Subalgebra.inv_mem_lmulCentralizer c.S (u := (BMaxPlus.isUnit_natCast p ε).unit)
    (by simp)

/-- If `v ∈ S_B` is left-regular and `v * y ∈ S_B`, then `y ∈ S_B`. -/
theorem mem_SB_of_isLeftRegular_mul {v y : BMaxPlus p ε} (hv : v ∈ c.SB ε)
    (hreg : IsLeftRegular v) (hy : v * y ∈ c.SB ε) : y ∈ c.SB ε :=
  Subalgebra.mem_lmulCentralizer_of_isLeftRegular_mul c.S hv hreg hy

variable (ε) in
/-- The ring `S_B` contains the image of `ℚ_p`. -/
theorem algebraMap_padic_mem_SB [Algebra ℤ_[p] (WittVector p (PreTilt A p))] (r : ℚ_[p]) :
    algebraMap ℚ_[p] (BMaxPlus p ε) r ∈ c.SB ε := by
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : ℤ_[p])) r
  -- `p ^ n r = a` is a `p`-adic integer, and `ℤ_p` maps to the constants of the chart
  refine c.mem_SB_of_isLeftRegular_mul (v := (p : BMaxPlus p ε) ^ n)
    (pow_mem (natCast_mem _ p) n) ((BMaxPlus.isUnit_natCast p ε).pow n).isRegular.left ?_
  have ha : (p : BMaxPlus p ε) ^ n * algebraMap ℚ_[p] (BMaxPlus p ε) r =
      algebraMap ℤ_[p] (BMaxPlus p ε) a := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BMaxPlus p ε), ← h, mul_comm]
    simp
  rw [ha, IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p (PreTilt A p)) (BMaxPlus p ε),
    PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] (WittVector p (PreTilt A p)))
      (TauCeti.WittVector.padicIntHom p (PreTilt A p)),
    ← TauCeti.WittVector.map_padicIntHom p (frobeniusFixedSubring (PreTilt A p) p f).subtype]
  exact c.algebraMap_mem_SB ε (c.map_subtype_mem_S _)

variable (ε) in
/-- The image of `E` in `B⁺_max` lies in `S_B`. -/
theorem algebraMap_E_mem_SB :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E ∈ c.SB ε :=
  c.algebraMap_mem_SB ε c.E_mem_S

variable (ε) in
/-- `S_B` contains `S[E/p]`. -/
theorem adjoin_E_div_p_le_SB :
    Algebra.adjoin c.S {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E *
      ((BMaxPlus.isUnit_natCast p ε).unit⁻¹ : (BMaxPlus p ε)ˣ)} ≤ c.SB ε :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (mul_mem (c.algebraMap_E_mem_SB ε) (c.inv_natCast_mem_SB ε)))

/-- **Uniqueness of the extension.** An `S`-linear endomorphism of `B⁺_max` that keeps the image
of `A_max` and agrees with `g` on the image of `A_inf` is the extension of `g`. -/
theorem eq_extendToBMaxPlus {g : Module.End c.S (WittVector p (PreTilt A p))}
    {G : Module.End c.S (BMaxPlus p ε)}
    (hG : Set.MapsTo G (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hGg : ∀ a, G (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (g a)) :
    G = c.extendToBMaxPlus hξ hE g := by
  have := c.isAdicComplete_aMax ε
  refine IsLocalizedModule.eq_extendEnd_of_comp_eq (c.toBMaxPlusₗ ε) (c.isSMulRegular_aMax ε)
    (c.exists_toAMaxₗ_eq_natCast_pow_smul_sub ε) (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hξ hE)
    (LinearMap.ext fun a ↦ ?_) hG
  simp only [LinearMap.comp_apply, toAMaxₗ_apply, toBMaxPlusₗ_apply,
    ← IsScalarTower.algebraMap_apply]
  exact hGg a

variable (ε) in
include c in
/-- Every element of `B⁺_max` has a multiple `r • x` in the image of `A_max`, for some `r ∈ S`
that is a nonzerodivisor on `B⁺_max`. -/
private theorem exists_smul_mem_range (x : BMaxPlus p ε) :
    ∃ r : c.S, IsSMulRegular (BMaxPlus p ε) r ∧
      r • x ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalizedModule.surj (.powers (p : c.S)) (c.toBMaxPlusₗ ε) x
  exact ⟨s, IsLocalizedModule.smul_injective (c.toBMaxPlusₗ ε) s, a, h.symm⟩

/-- **Membership in `S_B`.** An additive map of `B⁺_max` that keeps the image of `A_max` and sends
the image of `A_inf` into `S_B` takes all its values in `S_B`. -/
theorem map_mem_SB {T : BMaxPlus p ε →+ BMaxPlus p ε}
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hT₀ : ∀ a : WittVector p (PreTilt A p),
      T (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) ∈ c.SB ε)
    (y : BMaxPlus p ε) : T y ∈ c.SB ε := by
  refine Subalgebra.map_mem_lmulCentralizer_of_mapsTo_eq_zero c.S
    (A := (algebraMap (AMax p ε) (BMaxPlus p ε)).range) (c.exists_smul_mem_range ε)
    (fun G hG ↦ by rw [RingHom.coe_range]; exact hG) (by simpa only [RingHom.coe_range])
    (A₀ := Set.range (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)))
    (by rintro _ ⟨a, rfl⟩; exact hT₀ a) (fun H hH h₀ y ↦ ?_) y
  exact DFunLike.congr_fun (BMaxPlus.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero p ε
    (by simpa only [RingHom.coe_range] using hH) fun a ↦ h₀ _ ⟨a, rfl⟩) y

/-- The extension of an `S`-linear endomorphism of `A_inf` is linear over `S_B`. -/
theorem extendToBMaxPlus_apply_mul_of_mem_SB (g : Module.End c.S (WittVector p (PreTilt A p)))
    {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) (x : BMaxPlus p ε) :
    c.extendToBMaxPlus hξ hE g (y * x) = y * c.extendToBMaxPlus hξ hE g x :=
  c.mem_SB_iff.mp hy _ (c.extendToBMaxPlus_mapsTo hξ hE g) x

/-- An additive map of `B⁺_max` that keeps the image of `A_max`, composed with the extension of
`g`, takes its values in `S_B` when it sends the values of `g` into `S_B`. -/
theorem map_extendToBMaxPlus_mem_SB (T : BMaxPlus p ε →+ BMaxPlus p ε)
    (hT : Set.MapsTo T (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, T (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (g a)) ∈ c.SB ε)
    (y : BMaxPlus p ε) : T (c.extendToBMaxPlus hξ hE g y) ∈ c.SB ε :=
  c.map_mem_SB (T := T.comp (c.extendToBMaxPlus hξ hE g).toAddMonoidHom)
    (hT.comp (c.extendToBMaxPlus_mapsTo hξ hE g)) (fun a ↦ by simpa using hg a) y

/-- The extension of an `S`-linear endomorphism of `A_inf` with values in `S` takes its values in
`S_B`. -/
theorem extendToBMaxPlus_mem_SB {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, g a ∈ c.S) (y : BMaxPlus p ε) : c.extendToBMaxPlus hξ hE g y ∈ c.SB ε :=
  c.map_extendToBMaxPlus_mem_SB hξ hE (AddMonoidHom.id _) (Set.mapsTo_id _)
    (fun a ↦ c.algebraMap_mem_SB ε (hg a)) y

include hξ hE in
/-- The image of `E` in `B⁺_max` is regular. -/
theorem isRegular_algebraMap_E :
    IsRegular (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E) := by
  obtain ⟨u, hu⟩ := hE
  have h := isRegular_iff_mem_nonZeroDivisors.mpr
    (BMaxPlus.algebraMap_xi_mem_nonZeroDivisors p ε hξ)
  rw [← hu, map_mul] at h
  exact (isRegular_mul_iff.mp h).1

include hE in
/-- The image of `φ(E)` in `A_max` is `p` times a unit. -/
theorem associated_natCast_frobenius_E :
    Associated (p : AMax p ε)
      (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (WittVector.frobenius c.E)) := by
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact c.isDistinguished_E.associated_natCast_map_frobenius _
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
    ((Dvd.intro _ (AMax.natCast_mul_xiDivP p ε)).trans (map_dvd _ hE.symm.dvd))

include hE in
/-- The image of `φ(E)` in `B⁺_max` is a unit. -/
theorem isUnit_algebraMap_frobenius_E :
    IsUnit (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (WittVector.frobenius c.E)) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p ε) (BMaxPlus p ε)]
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  exact c.isDistinguished_E.isUnit_map_frobenius _ _
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))
    ((Dvd.intro _ (AMax.natCast_mul_xiDivP p ε)).trans (map_dvd _ hE.symm.dvd))
    (BMaxPlus.isUnit_natCast p ε)

/-- The inverse of the image of `φ(E)` in `B⁺_max` lies in `S_B`. -/
theorem inv_frobenius_E_mem_SB :
    (↑(c.isUnit_algebraMap_frobenius_E hE).unit⁻¹ : BMaxPlus p ε) ∈ c.SB ε := by
  refine Subalgebra.inv_mem_lmulCentralizer c.S ?_
  rw [IsUnit.unit_spec]
  exact c.algebraMap_mem_SB ε (c.frobenius_mem_S c.E_mem_S)

/-- **Frobenius conjugates of an extension.** Every `S`-linear endomorphism `g` of `A_inf` has a
Frobenius conjugate `g' = φ⁻¹ g φ`, again `S`-linear, and the extensions `ĝ`, `ĝ'` of `g`, `g'` to
`B⁺_max` satisfy `φ ∘ ĝ' = ĝ ∘ φ`. -/
theorem exists_frobenius_extendToBMaxPlus_eq (g : Module.End c.S (WittVector p (PreTilt A p))) :
    ∃ g' : Module.End c.S (WittVector p (PreTilt A p)),
      (∀ a, frobeniusEquiv p (PreTilt A p) (g' a) = g (frobeniusEquiv p (PreTilt A p) a)) ∧
      ∀ y : BMaxPlus p ε, BMaxPlus.frobenius p ε (c.extendToBMaxPlus hξ hE g' y) =
        c.extendToBMaxPlus hξ hE g (BMaxPlus.frobenius p ε y) := by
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
  -- the difference of the two sides is additive, keeps `A_max` and vanishes on `A_inf`
  refine ⟨g', hg', fun y ↦ sub_eq_zero.mp (DFunLike.congr_fun
    (BMaxPlus.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero p ε
      (H := (BMaxPlus.frobenius p ε).toAddMonoidHom.comp
          (c.extendToBMaxPlus hξ hE g').toAddMonoidHom -
        (c.extendToBMaxPlus hξ hE g).toAddMonoidHom.comp
          (BMaxPlus.frobenius p ε).toAddMonoidHom) ?_ fun a ↦ ?_) y)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x₁, hx₁⟩ := c.extendToBMaxPlus_mapsTo hξ hE g' ⟨x, rfl⟩
    obtain ⟨x₂, hx₂⟩ := c.extendToBMaxPlus_mapsTo hξ hE g ⟨AMax.frobenius p ε x, rfl⟩
    exact ⟨AMax.frobenius p ε x₁ - x₂, by
      simp [← hx₁, hx₂, BMaxPlus.frobenius_algebraMap]⟩
  · rw [sub_apply, sub_eq_zero]
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, extendToBMaxPlus_apply,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      BMaxPlus.frobenius_algebraMap_wittVector]
    exact congrArg _ (hg' a)

variable [IsDomain (PreTilt A p)]

variable (hϖ : c.uniformizer ≠ 0)

/-- The extension to `B⁺_max` of the `i`-th coordinate of `c.adicBasis`, viewed in `A_inf`. -/
noncomputable def extendedCoord (i : c.adicBasisIndex hϖ) : Module.End c.S (BMaxPlus p ε) :=
  c.extendToBMaxPlus hξ hE
    (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis hϖ).coord i)

/-- The extended coordinate is the extension of the coordinate. -/
theorem extendedCoord_def (i : c.adicBasisIndex hϖ) :
    c.extendedCoord hξ hE hϖ i = c.extendToBMaxPlus hξ hE
      (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis hϖ).coord i) :=
  (rfl)

/-- On the image of `A_inf`, the extended coordinate is the coordinate. -/
@[simp]
theorem extendedCoord_algebraMap (i : c.adicBasisIndex hϖ) (a : WittVector p (PreTilt A p)) :
    c.extendedCoord hξ hE hϖ i (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).coord i a) := by
  simp only [extendedCoord, extendToBMaxPlus_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
    Algebra.algebraMap_ofSubsemiring_apply]

/-- The extended coordinates take their values in `S_B`. -/
theorem extendedCoord_mem_SB (i : c.adicBasisIndex hϖ) (y : BMaxPlus p ε) :
    c.extendedCoord hξ hE hϖ i y ∈ c.SB ε :=
  c.extendToBMaxPlus_mem_SB hξ hE (fun a ↦ ((c.adicBasis hϖ).coord i a).property) y

/-- The extended coordinates are linear over `S_B`. -/
theorem extendedCoord_mul_of_mem_SB (i : c.adicBasisIndex hϖ) {y : BMaxPlus p ε}
    (hy : y ∈ c.SB ε) (x : BMaxPlus p ε) :
    c.extendedCoord hξ hE hϖ i (y * x) = y * c.extendedCoord hξ hE hϖ i x :=
  c.extendToBMaxPlus_apply_mul_of_mem_SB hξ hE _ hy x

/-- The extended coordinates keep the image of `A_max`. -/
theorem extendedCoord_mapsTo (i : c.adicBasisIndex hϖ) :
    Set.MapsTo (c.extendedCoord hξ hE hϖ i) (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))) :=
  c.extendToBMaxPlus_mapsTo hξ hE _

/-- The extended coordinate at `c.oneIndex` fixes `S_B` pointwise. -/
theorem extendedCoord_oneIndex_eq_self {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) y = y := by
  have h₀ : (c.adicBasis hϖ).coord (c.oneIndex hϖ) 1 = 1 := by
    rw [← c.coord₀_def]
    simpa only [OneMemClass.coe_one] using c.coord₀_coe hϖ 1
  have h₁ : c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) 1 = 1 := by
    simpa only [map_one, h₀, OneMemClass.coe_one] using
      c.extendedCoord_algebraMap hξ hE hϖ (c.oneIndex hϖ) 1
  exact Subalgebra.apply_eq_self_of_mem_lmulCentralizer c.S hy
    (c.extendedCoord_mapsTo hξ hE hϖ _) h₁

include hξ hE in
/-- The Frobenius of `B⁺_max` maps `S_B` into itself. -/
theorem frobenius_mem_SB {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    BMaxPlus.frobenius p ε y ∈ c.SB ε := by
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  rw [← c.extendedCoord_oneIndex_eq_self hξ hE hϖ hy]
  refine c.map_extendToBMaxPlus_mem_SB hξ hE (BMaxPlus.frobenius p ε).toAddMonoidHom ?_
    (fun a ↦ ?_) y
  · rintro _ ⟨x, rfl⟩
    exact ⟨AMax.frobenius p ε x, (BMaxPlus.frobenius_algebraMap p ε x).symm⟩
  · rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      BMaxPlus.frobenius_algebraMap_wittVector]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_ofSubsemiring_apply, WittVector.frobeniusEquiv_apply]
    exact c.algebraMap_mem_SB ε (c.frobenius_mem_S ((c.adicBasis hϖ).coord _ a).property)

/-- **Expansion in the extended coordinates.** For every `y ∈ B⁺_max` and `m`, for all large
enough finite sets `F` of indices, `y - ∑ i ∈ F, b i * extendedCoord i y` is `p ^ m` times an
element of the image of `A_max`. -/
theorem eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul (y : BMaxPlus p ε) (m : ℕ) :
    ∀ᶠ F : Finset (c.adicBasisIndex hϖ) in Filter.atTop, ∃ w : AMax p ε,
      y - ∑ i ∈ F,
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) *
          c.extendedCoord hξ hE hϖ i y =
          (p : BMaxPlus p ε) ^ m * algebraMap (AMax p ε) (BMaxPlus p ε) w := by
  obtain ⟨K, a, w, hy⟩ := BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul p ε m y
  obtain ⟨N, hN⟩ := c.exists_maximalIdeal_pow_le (K + m)
  filter_upwards [(c.adicBasis hϖ).eventually_sub_sum_mem a N] with F hF
  obtain ⟨x, hx⟩ := (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hξ hE (K + m) _).mpr
    (Submodule.smul_mono_left hN hF)
  choose v hv using fun i ↦ c.extendedCoord_mapsTo hξ hE hϖ i (Set.mem_range_self w)
  refine ⟨x + w - ∑ i ∈ F,
    algebraMap (WittVector p (PreTilt A p)) (AMax p ε) ((c.adicBasis hϖ).b i) * v i, ?_⟩
  have hext (i : c.adicBasisIndex hϖ) : (p : BMaxPlus p ε) ^ K * c.extendedCoord hξ hE hϖ i y =
      algebraMap c.S (BMaxPlus p ε) ((c.adicBasis hϖ).coord i a) +
        (p : BMaxPlus p ε) ^ (K + m) * algebraMap (AMax p ε) (BMaxPlus p ε) (v i) := by
    rw [← c.extendedCoord_mul_of_mem_SB hξ hE hϖ i (pow_mem (natCast_mem _ p) K), hy, map_add,
      c.extendedCoord_mul_of_mem_SB hξ hE hϖ i (pow_mem (natCast_mem _ p) (K + m)),
      c.extendedCoord_algebraMap, ← hv, algebraMap_S_eq]
  have hxB : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a =
      ∑ i ∈ F, algebraMap c.S (BMaxPlus p ε) ((c.adicBasis hϖ).coord i a) *
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) +
      (p : BMaxPlus p ε) ^ (K + m) * algebraMap (AMax p ε) (BMaxPlus p ε) x := by
    have h := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) hx
    simp only [toAMaxₗ_apply, Algebra.smul_def, map_pow, map_natCast, map_sub, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply] at h
    rw [← h]
    ring
  have hsum : (p : BMaxPlus p ε) ^ K * ∑ i ∈ F,
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) *
        c.extendedCoord hξ hE hϖ i y =
      ∑ i ∈ F, algebraMap c.S (BMaxPlus p ε) ((c.adicBasis hϖ).coord i a) *
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) +
      (p : BMaxPlus p ε) ^ (K + m) * ∑ i ∈ F,
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) *
          algebraMap (AMax p ε) (BMaxPlus p ε) (v i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, hext]
    ring
  refine ((BMaxPlus.isUnit_natCast p ε).pow K).isRegular.left ?_
  simp only [mul_sub, hsum, hy, map_sub, map_add, map_sum, map_mul,
    ← IsScalarTower.algebraMap_apply]
  rw [hxB]
  ring

/-- The extended coordinates of a chart separate the elements of `B⁺_max`. -/
theorem eq_zero_of_forall_extendedCoord_eq_zero {y : BMaxPlus p ε}
    (h : ∀ i, c.extendedCoord hξ hE hϖ i y = 0) : y = 0 := by
  obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  -- `p ^ k y` comes from `a ∈ A_max`, and the expansion shows that every power of `p` divides `a`
  suffices ha0 : a = 0 by
    refine ((BMaxPlus.isUnit_natCast p ε).pow k).mul_left_eq_zero.mp ?_
    simpa [ha0] using ha
  refine IsHausdorff.eq_zero_of_forall_pow_dvd (p : AMax p ε) fun m ↦ ?_
  obtain ⟨F, w, hw⟩ :=
    (c.eventually_exists_sub_sum_extendedCoord_eq_natCast_pow_mul hξ hE hϖ y m).exists
  simp only [h, mul_zero, Finset.sum_const_zero, sub_zero] at hw
  refine ⟨w * p ^ k, BMaxPlus.algebraMap_injective p ε ?_⟩
  simp only [map_mul, map_pow, map_natCast] at ha ⊢
  rw [← ha, hw, mul_assoc]

/-- Let `ν ∈ S` divide `ξ - p b`. For `y ∈ A_max`, `M : ℕ` and every index `i`, the extended
coordinate at `i` satisfies `p ^ M * extendedCoord i y = s + ν ^ M * w` with `s ∈ S` and
`w ∈ S_B`. -/
theorem exists_natCast_pow_mul_extendedCoord_eq_add (i : c.adicBasisIndex hϖ) (ν : c.S)
    {b : WittVector p (PreTilt A p)} (hν : (ν : WittVector p (PreTilt A p)) ∣ xi p ε - p * b)
    (y : AMax p ε) (M : ℕ) :
    ∃ s : c.S, ∃ w ∈ c.SB ε, (p : BMaxPlus p ε) ^ M *
        c.extendedCoord hξ hE hϖ i (algebraMap (AMax p ε) (BMaxPlus p ε) y) =
      algebraMap c.S (BMaxPlus p ε) s + algebraMap c.S (BMaxPlus p ε) ν ^ M * w := by
  obtain ⟨a, x, hb⟩ := AMax.exists_natCast_pow_mul_eq_algebraMap_add p ε hν M y
  refine ⟨(c.adicBasis hϖ).coord i a,
    c.extendedCoord hξ hE hϖ i (algebraMap (AMax p ε) (BMaxPlus p ε) x),
    c.extendedCoord_mem_SB hξ hE hϖ _ _, ?_⟩
  have h := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) hb
  simp only [map_add, map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at h
  rw [← c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem (natCast_mem _ p) M), h, map_add,
    c.extendedCoord_algebraMap, ← c.algebraMap_S_eq ε ν,
    c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem ((c.SB ε).algebraMap_mem ν) M)]
  simp only [algebraMap_S_eq]

include hξ hE in
/-- Let `δ ∈ S` divide `ξ - p b` for some `b ∈ A_inf`. For every `y ∈ S_B` and all large enough
`m`, there are `s ∈ S` and `w ∈ S_B` with `p ^ m * y = s + δ * w`. -/
theorem eventually_exists_natCast_pow_mul_eq_add_mul {δ b : WittVector p (PreTilt A p)}
    (hδ : δ ∈ c.S) (hδξ : δ ∣ xi p ε - p * b) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ s ∈ c.S, ∃ w ∈ c.SB ε, (p : BMaxPlus p ε) ^ m * y =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) s +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) δ * w := by
  have hϖ := c.uniformizer_ne_zero_of_associated hξ hE
  obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  filter_upwards [Filter.Ioi_mem_atTop k] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨s, w, hw, h⟩ := c.exists_natCast_pow_mul_extendedCoord_eq_add hξ hE hϖ (c.oneIndex hϖ)
    ⟨δ, hδ⟩ hδξ ((p : AMax p ε) ^ n * a) 1
  refine ⟨s, s.property, w, hw, ?_⟩
  have hya : algebraMap (AMax p ε) (BMaxPlus p ε) ((p : AMax p ε) ^ n * a) =
      (p : BMaxPlus p ε) ^ (n + k) * y := by
    dsimp only at ha
    rw [map_mul, ← ha, map_pow, map_pow, map_natCast]
    ring
  rw [hya, c.extendedCoord_mul_of_mem_SB hξ hE hϖ _ (pow_mem (natCast_mem _ p) (n + k)),
    c.extendedCoord_oneIndex_eq_self hξ hE hϖ hy, algebraMap_S_eq, algebraMap_S_eq] at h
  linear_combination h

include hξ hE in
/-- For every `y ∈ S_B` and all large enough `m`, there are `w` in the Witt vectors of the constants
of the chart and `x ∈ S_B` with `p ^ m * y = w + z * x`. -/
theorem eventually_exists_natCast_pow_mul_eq_add_z_mul {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      ∃ x ∈ c.SB ε, (p : BMaxPlus p ε) ^ m * y =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z * x := by
  obtain ⟨b, hb⟩ := c.exists_z_dvd_xi_sub_natCast_mul hE
  filter_upwards [c.eventually_exists_natCast_pow_mul_eq_add_mul hξ hE c.z_mem_S hb hy]
    with m ⟨s, hs, x, hx, h⟩
  obtain ⟨w, t, ht, hst⟩ := c.exists_eq_const_add_z_mul hs
  refine ⟨w, algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) t + x,
    add_mem (c.algebraMap_mem_SB ε ht) hx, ?_⟩
  rw [h, hst, map_add, map_mul]
  ring

include hξ hE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf`, and
let `δ ∈ S` divide `ξ - p b` for some `b ∈ A_inf` and divide `σW s - s` for every `s ∈ S`. Then
`δ` divides `σ y - y` for every `y ∈ S_B`. -/
theorem algebraMap_dvd_map_sub {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    {δ b : WittVector p (PreTilt A p)} (hδ : δ ∈ c.S) (hδξ : δ ∣ xi p ε - p * b)
    (hS : ∀ s ∈ c.S, δ ∣ σW s - s) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) δ ∣ σ y - y := by
  -- write `p ^ m y = s + δ w` with `s ∈ S` and `w ∈ S_B`, and apply `σ`
  obtain ⟨m, s, hs, w, -, h⟩ :=
    (c.eventually_exists_natCast_pow_mul_eq_add_mul hξ hE hδ hδξ hy).exists
  refine dvd_map_sub_of_unit_mul_sub (w := algebraMap _ _ s) ?_
    ((BMaxPlus.isUnit_natCast p ε).pow m) (by simp) ?_ ⟨w, by rw [h]; ring⟩
  · rw [hσ]
    exact map_dvd _ (dvd_sub_self_right.mp (hS δ hδ))
  · rw [hσ, ← map_sub]
    exact map_dvd _ (hS s hs)

include hξ hE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf` that
fixes the Witt vectors of the constants of the chart and with `z ∣ σW z` (for instance a Galois
automorphism that fixes the constants of the chart). Then `z` divides `σ y - y` for every
`y ∈ S_B`. -/
theorem z_dvd_map_sub {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hz : c.z ∣ σW c.z) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ∣ σ y - y := by
  obtain ⟨b, hb⟩ := c.exists_z_dvd_xi_sub_natCast_mul hE
  exact c.algebraMap_dvd_map_sub hξ hE hσ c.z_mem_S hb
    (fun s hs ↦ c.dvd_map_sub σW hconst (dvd_sub_self_right.mpr hz) hs) hy

include hξ hE in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf` that
moves every `s ∈ S` by a multiple of `E`. Then `E` divides `σ y - y` for every `y ∈ S_B`. -/
theorem algebraMap_E_dvd_map_sub {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    (hS : ∀ s ∈ c.S, c.E ∣ σW s - s) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E ∣ σ y - y :=
  c.algebraMap_dvd_map_sub hξ hE hσ c.E_mem_S (b := 0) (by rw [mul_zero, sub_zero]; exact hE.dvd)
    hS hy

include hξ hE in
/-- Let `p` be a nonzerodivisor of `A` and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that moves every `s ∈ S` by a multiple of `E`. Let
`ν ∈ A_inf` divide every `a` with `θ (φ ^ (m + 1) a) = 0` for all `m`. If `σ y - y = z b` with
`y ∈ S_B`, then `ν ∣ b` in `B⁺_max`. -/
theorem dvd_of_map_sub_eq_z_mul
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hS : ∀ s ∈ c.S, c.E ∣ σW s - s) {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    (hp : (p : A) ∈ nonZeroDivisors A) {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[m + 1] a) = 0) → ν ∣ a)
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε)
    {b : BMaxPlus p ε}
    (hb : σ y - y = algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z * b) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ν ∣ b := by
  have hθ : fontaineTheta A p (xi p ε) = 0 := by
    obtain ⟨u, hu⟩ := hE
    rw [← hu, map_mul, c.fontaineTheta_E, zero_mul]
  -- test `ν ∣ b` by `θ ∘ φ ^ (m + 1)`: `φ ^ (m + 1) (σ y - y)` is a multiple of `E`
  refine BMaxPlus.dvd_of_forall_theta_iterate_frobenius_eq_zero p ε hξ hθ hp
    (s := fun m ↦ m + 1) hν fun m ↦ ?_
  have hy' : (BMaxPlus.frobenius p ε)^[m + 1] y ∈ c.SB ε :=
    Set.MapsTo.iterate (fun _ ↦ c.frobenius_mem_SB hξ hE) _ hy
  obtain ⟨u, hu⟩ := c.algebraMap_E_dvd_map_sub hξ hE hσ hS hy'
  have h1 := congrArg (BMaxPlus.frobenius p ε)^[m + 1] hb
  rw [iterate_map_sub, hφ.iterate_left (m + 1) y, hu, iterate_map_mul,
    BMaxPlus.iterate_frobenius_algebraMap_wittVector] at h1
  have h2 := congrArg (BMaxPlus.theta p ε hξ hθ) h1
  rw [map_mul, map_mul, BMaxPlus.theta_algebraMap_wittVector,
    BMaxPlus.theta_algebraMap_wittVector, c.fontaineTheta_E, map_zero, zero_mul, eq_comm,
    (c.isUnit_algebraMap_fontaineTheta_iterate_frobeniusEquiv_z _).mul_right_eq_zero] at h2
  exact h2

include hξ hE in
/-- Let `p` be a nonzerodivisor of `A` and let `σ` commute with the Frobenius of `B⁺_max` and
extend a ring endomorphism `σW` of `A_inf` that fixes the constants of the chart and satisfies
`E ∣ σW z - z` and `z ∣ σW z`. Let `ν ∈ A_inf` divide every `a` with
`θ (φ ^ (m + 1) a) = 0` for all `m`. Then `z ν ∣ σ y - y` for every `y ∈ S_B`. -/
theorem z_mul_dvd_map_sub {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    (hp : (p : A) ∈ nonZeroDivisors A) {ν : WittVector p (PreTilt A p)}
    (hν : ∀ a, (∀ m, fontaineTheta A p ((frobeniusEquiv p (PreTilt A p))^[m + 1] a) = 0) → ν ∣ a)
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hEz : c.E ∣ σW c.z - c.z) (hz : c.z ∣ σW c.z)
    (hφ : Function.Commute (BMaxPlus.frobenius p ε) σ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (c.z * ν) ∣ σ y - y := by
  obtain ⟨b, hb⟩ := c.z_dvd_map_sub hξ hE hσ hconst hz hy
  obtain ⟨d, rfl⟩ := c.dvd_of_map_sub_eq_z_mul hξ hE
    (fun s hs ↦ c.dvd_map_sub σW hconst hEz hs) hσ hp hν hφ hy hb
  exact ⟨d, by rw [hb, map_mul]; ring⟩

end TauCeti.Perfectoid.Chart
