/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.AdicBasis
public import TauCeti.RingTheory.Perfectoid.Chart.Divisibility
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.AMax.Contraction
public import TauCeti.RingTheory.AdicCompletion.SaturatedExtension.Endomorphism
public import TauCeti.Algebra.Algebra.Subalgebra.LmulCentralizer
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Perfectoid.AMax.Theta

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
image of `A_max` and sends `A_inf` into `S_B` takes all its values in `S_B`; this gives that the
extended coordinates of `c.adicBasis`, Frobenius and the inverse of `φ(E)` land in `S_B`.

## Main definitions

* `TauCeti.Perfectoid.Chart.extendToBMaxPlus`: the extension of `S`-linear endomorphisms of `A_inf`
  to `B⁺_max`, an `S`-algebra homomorphism.
* `TauCeti.Perfectoid.Chart.SB`: the ring `S_B` of the chart.
* `TauCeti.Perfectoid.Chart.extendedCoord`: the extension of the `i`-th coordinate of
  `c.adicBasis`.

## Main results

* `TauCeti.Perfectoid.Chart.exists_toAMaxₗ_eq_natCast_pow_smul_iff`: `p ^ n` divides `a` in
  `A_max` if and only if `a ∈ (p, E) ^ n • ⊤`.
* `TauCeti.Perfectoid.Chart.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero`: an additive map of
  `B⁺_max` that keeps the image of `A_max` and kills `A_inf` is zero.
* `TauCeti.Perfectoid.Chart.eq_extendToBMaxPlus`: uniqueness of the extension.
* `TauCeti.Perfectoid.Chart.mem_SB_iff`: the defining property of `S_B`.
* `TauCeti.Perfectoid.Chart.map_mem_SB`: the criterion for taking values in `S_B`.
* `TauCeti.Perfectoid.Chart.extendToBMaxPlus_mul`: the extensions are `S_B`-linear.
* `TauCeti.Perfectoid.Chart.extendedCoord_oneIndex_eq_self`: the extended retraction onto `S` is
  the identity on `S_B`.
* `TauCeti.Perfectoid.Chart.adjoin_E_div_p_le_SB`, `TauCeti.Perfectoid.Chart.inv_natCast_mem_SB`,
  `TauCeti.Perfectoid.Chart.inv_frobenius_E_mem_SB`, `TauCeti.Perfectoid.Chart.frobenius_mem_SB`:
  `S[E/p] ⊆ S_B`, `1/p ∈ S_B`, `1/φ(E) ∈ S_B` and `φ(S_B) ⊆ S_B`.
* `TauCeti.Perfectoid.Chart.eventually_sub_sum_extendedCoord`: expansion of `B⁺_max` in the
  extended coordinates, modulo `p ^ m A_max`.
* `TauCeti.Perfectoid.Chart.eventually_exists_natCast_pow_mul_eq_add_z_mul`: `p ^ m y = w + z x`
  with `w` a constant of the chart and `x ∈ S_B`, for `y ∈ S_B`.
* `TauCeti.Perfectoid.Chart.z_dvd_map_sub`: `z ∣ σ y - y` for `y ∈ S_B` and `σ` induced by an
  endomorphism of `A_inf` fixing the constants with `z ∣ σ z`, such as a Galois automorphism.

## Provenance

Adapted from the community Riemann Hypothesis project
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descending from `grh-lean`, https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.extendToBPlus`,
`New.Lift.Chart.bicommutant`, `New.Lift.Chart.eq_zero_of_map_ainfToBPlus_eq_zero`,
`New.Lift.Chart.extendToBPlus_mul`, `New.Lift.Chart.extendedCoord_mem_bicommutant`,
`New.Lift.Chart.extendedCoord_oneIndex_eq_self`, `New.Lift.Chart.exists_bicommutant_mul_p_eq_one`,
`New.Lift.Chart.exists_bicommutant_mul_phi_E_eq_one`, `New.Lift.Chart.frobEnd_mem_bicommutant`,
`New.Lift.Chart.eventually_approx_sum_extendedCoord`,
`New.Lift.Chart.exists_pow_mul_extendedCoord_eq_add`,
`New.Lift.Chart.eventually_exists_pow_mul_eq_add_z_mul`, `New.Lift.Chart.z_dvd_sub`), stated for a
chart over any `p`-adically complete ring `A` with the conditions on `ε` above. The extension is
built from the general principle `IsLocalizedModule.extendEnd` instead of a graph saturation, the
Galois and Frobenius statements are made for ring endomorphisms with the needed properties instead
of the action of `G_p`, and `φ(E) ∼ p` in `A_max` is computed from `E = z ^ e A(z) + p`.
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
theorem exists_toAMaxₗ_eq_pow_smul_sub (y : AMax p ε) :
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
  obtain ⟨u, hEu⟩ := hE
  have hspan : (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩}).map
      (algebraMap c.S (WittVector p (PreTilt A p))) =
        Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, Algebra.algebraMap_ofSubsemiring_apply, ← hEu,
      Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_right_unit u.isUnit]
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
    IsLocalizedModule (Submonoid.powers (p : c.S)) (c.toBMaxPlusₗ ε) := by
  refine isLocalizedModule_iff_isLocalization.mpr ?_
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, map_natCast]
  infer_instance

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
    (c.exists_toAMaxₗ_eq_pow_smul_sub ε) (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hξ hE)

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

/-- The extension of an `S`-linear endomorphism of `A_inf` keeps the image of `A_max`. -/
theorem extendToBMaxPlus_mem_endsKeepingAMax (g : Module.End c.S (WittVector p (PreTilt A p))) :
    c.extendToBMaxPlus hξ hE g ∈ c.endsKeepingAMax ε :=
  c.extendToBMaxPlus_mapsTo hξ hE g

variable (ε) in
/-- The inverse of `p` in `B⁺_max` lies in `S_B`. -/
theorem inv_natCast_mem_SB :
    (((BMaxPlus.isUnit_natCast p ε).unit⁻¹ : (BMaxPlus p ε)ˣ) : BMaxPlus p ε) ∈ c.SB ε :=
  Subalgebra.inv_mem_lmulCentralizer c.S (u := (BMaxPlus.isUnit_natCast p ε).unit)
    (by simp)

variable (ε) in
/-- The image of `E` in `B⁺_max` lies in `S_B`. -/
theorem algebraMap_E_mem_SB :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E ∈ c.SB ε := by
  have h := (c.SB ε).algebraMap_mem (⟨c.E, c.E_mem_S⟩ : c.S)
  rwa [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
    Algebra.algebraMap_ofSubsemiring_apply] at h

variable (ε) in
/-- `S_B` contains `S[E/p]`. -/
theorem adjoin_E_div_p_le_SB :
    Algebra.adjoin c.S {algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.E *
      ((BMaxPlus.isUnit_natCast p ε).unit⁻¹ : (BMaxPlus p ε)ˣ)} ≤ c.SB ε :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (mul_mem (c.algebraMap_E_mem_SB ε) (c.inv_natCast_mem_SB ε)))

include c in
/-- An additive map of `B⁺_max` that keeps the image of `A_max` and kills the image of `A_inf` is
zero. -/
theorem eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero {H : BMaxPlus p ε →+ BMaxPlus p ε}
    (hmaps : Set.MapsTo H (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hH : ∀ a : WittVector p (PreTilt A p),
      H (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) = 0) :
    H = 0 := by
  have := c.isAdicComplete_aMax ε
  refine IsLocalizedModule.eq_zero_of_mapsTo_range_of_comp_eq_zero_of_saturated_dense
    (c.toBMaxPlusₗ ε) (c.toBMaxPlusₗ ε) (c.isSMulRegular_aMax ε)
    (c.exists_toAMaxₗ_eq_pow_smul_sub ε) (fun x ↦ ?_) hmaps (fun a ↦ ?_)
  · simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
  · simpa [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p ε)
      (BMaxPlus p ε)] using hH a

/-- **Uniqueness of the extension.** An `S`-linear endomorphism of `B⁺_max` that keeps the image
of `A_max` and agrees with `g` on the image of `A_inf` is the extension of `g`. -/
theorem eq_extendToBMaxPlus {g : Module.End c.S (WittVector p (PreTilt A p))}
    {G : Module.End c.S (BMaxPlus p ε)}
    (hG : Set.MapsTo G (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    (hGg : ∀ a, G (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (g a)) :
    G = c.extendToBMaxPlus hξ hE g := by
  ext y
  refine sub_eq_zero.mp (DFunLike.congr_fun (c.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero
    (H := (G - c.extendToBMaxPlus hξ hE g).toAddMonoidHom) ?_ fun a ↦ ?_) y)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y₁, hy₁⟩ := hG (Set.mem_range_self x)
    obtain ⟨y₂, hy₂⟩ := c.extendToBMaxPlus_mapsTo hξ hE g (Set.mem_range_self x)
    exact ⟨y₁ - y₂, by simp [hy₁, hy₂]⟩
  · simp [hGg]

variable (ε) in
include c in
/-- Every element of `B⁺_max` has a power-of-`p` multiple in the image of `A_max`. -/
theorem exists_smul_mem_range (x : BMaxPlus p ε) :
    ∃ r : c.S, IsSMulRegular (BMaxPlus p ε) r ∧
      r • x ∈ (algebraMap (AMax p ε) (BMaxPlus p ε)).range := by
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) x
  refine ⟨(p : c.S) ^ n, fun y z h ↦ ((BMaxPlus.isUnit_natCast p ε).pow n).isRegular.left ?_,
    a, ?_⟩
  · simpa [Algebra.smul_def] using h
  · simp [Algebra.smul_def, ← ha, mul_comm]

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
  exact DFunLike.congr_fun (c.eq_zero_of_mapsTo_of_forall_algebraMap_eq_zero
    (by simpa only [RingHom.coe_range] using hH) fun a ↦ h₀ _ ⟨a, rfl⟩) y

/-- The extension of an `S`-linear endomorphism of `A_inf` is linear over `S_B`. -/
theorem extendToBMaxPlus_mul (g : Module.End c.S (WittVector p (PreTilt A p)))
    {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) (x : BMaxPlus p ε) :
    c.extendToBMaxPlus hξ hE g (y * x) = y * c.extendToBMaxPlus hξ hE g x :=
  (Subalgebra.mem_lmulCentralizer_iff c.S).mp hy _
    (c.extendToBMaxPlus_mem_endsKeepingAMax hξ hE g) x

/-- The extension of an `S`-linear endomorphism of `A_inf` with values in `S` takes its values in
`S_B`. -/
theorem extendToBMaxPlus_mem_SB {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, g a ∈ c.S) (y : BMaxPlus p ε) : c.extendToBMaxPlus hξ hE g y ∈ c.SB ε :=
  c.map_mem_SB (T := (c.extendToBMaxPlus hξ hE g).toAddMonoidHom)
    (c.extendToBMaxPlus_mapsTo hξ hE g) (fun a ↦ by
      have h := (c.SB ε).algebraMap_mem (⟨g a, hg a⟩ : c.S)
      rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply] at h
      simp only [LinearMap.toAddMonoidHom_coe, extendToBMaxPlus_apply]
      exact h) y

/-- A ring endomorphism of `B⁺_max` that keeps the image of `A_max`, composed with the extension of
`g`, takes its values in `S_B` when it sends the values of `g` into `S_B`. -/
theorem ringHom_extendToBMaxPlus_mem_SB (σ : BMaxPlus p ε →+* BMaxPlus p ε)
    (hσ : Set.MapsTo σ (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε)))
      (Set.range (algebraMap (AMax p ε) (BMaxPlus p ε))))
    {g : Module.End c.S (WittVector p (PreTilt A p))}
    (hg : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (g a)) ∈ c.SB ε)
    (y : BMaxPlus p ε) : σ (c.extendToBMaxPlus hξ hE g y) ∈ c.SB ε :=
  c.map_mem_SB (T := σ.toAddMonoidHom.comp (c.extendToBMaxPlus hξ hE g).toAddMonoidHom)
    (hσ.comp (c.extendToBMaxPlus_mapsTo hξ hE g)) (fun a ↦ by simpa using hg a) y

include hξ hE in
/-- The image of `φ(E)` in `A_max` is `p` times a unit. -/
theorem associated_natCast_frobenius_E :
    Associated (p : AMax p ε)
      (algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (WittVector.frobenius c.E)) := by
  obtain ⟨u, hEu⟩ := hE
  have hspan : Ideal.span {c.E, (p : WittVector p (PreTilt A p))} =
      Ideal.span {(p : WittVector p (PreTilt A p)), xi p ε} := by
    rw [Set.pair_comm, ← hEu, Ideal.span_insert, Ideal.span_insert,
      Ideal.span_singleton_mul_right_unit u.isUnit]
  obtain ⟨d, hd⟩ : (p : AMax p ε) ^ 2 ∣
      algebraMap (WittVector p (PreTilt A p)) (AMax p ε) ((c.z ^ c.e) ^ p) :=
    (AMax.natCast_pow_dvd_algebraMap_iff p ε hξ).mpr (Ideal.pow_le_pow_right
      (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow (hspan ▸ c.z_pow_mem_span_E_p) p))
  have hzz : (c.z ^ p) ^ c.e = (c.z ^ c.e) ^ p := by ring
  have h_eq : algebraMap (WittVector p (PreTilt A p)) (AMax p ε) (WittVector.frobenius c.E) =
      p * (p * (d * algebraMap (WittVector p (PreTilt A p)) (AMax p ε)
        (WittVector.frobenius (c.seriesMap c.unitSeries))) + 1) := by
    rw [c.E_def, map_add, map_mul, map_pow, map_natCast, c.z_def, WittVector.frobenius_teichmuller,
      ← c.z_def, hzz, map_add, map_mul, hd, map_natCast]
    ring
  have : IsAdicComplete (Ideal.span {(p : AMax p ε)}) (AMax p ε) :=
    AdicCompletion.isAdicComplete_span_natCast p
  have hj := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _
    (Ideal.mem_span_singleton_self (p : AMax p ε)))
    (d * algebraMap (WittVector p (PreTilt A p)) (AMax p ε)
      (WittVector.frobenius (c.seriesMap c.unitSeries)))
  exact ⟨hj.unit, by rw [h_eq, IsUnit.unit_spec]⟩

include hξ hE in
/-- The image of `φ(E)` in `B⁺_max` is a unit. -/
theorem isUnit_algebraMap_frobenius_E :
    IsUnit (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (WittVector.frobenius c.E)) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p (PreTilt A p)) (AMax p ε) (BMaxPlus p ε)]
  exact ((c.associated_natCast_frobenius_E hξ hE).map
    (algebraMap (AMax p ε) (BMaxPlus p ε))).isUnit
    (by rw [map_natCast]; exact BMaxPlus.isUnit_natCast p ε)

/-- The inverse of the image of `φ(E)` in `B⁺_max` lies in `S_B`. -/
theorem inv_frobenius_E_mem_SB :
    (↑(c.isUnit_algebraMap_frobenius_E hξ hE).unit⁻¹ : BMaxPlus p ε) ∈ c.SB ε := by
  refine Subalgebra.inv_mem_lmulCentralizer c.S ?_
  have h := (c.SB ε).algebraMap_mem (⟨_, c.frobenius_mem_S c.E_mem_S⟩ : c.S)
  rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply] at h
  rw [IsUnit.unit_spec]
  exact h

variable [IsDomain (PreTilt A p)]

/-- A power of the maximal ideal `(p, z)` of `S` lies in `(p, E) ^ n`. -/
theorem exists_maximalIdeal_pow_smul_le (n : ℕ) :
    ∃ N : ℕ, (IsLocalRing.maximalIdeal c.S ^ N • ⊤ : Submodule c.S (WittVector p (PreTilt A p))) ≤
      Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩} ^ n • ⊤ := by
  have hzE : (⟨c.z, c.z_mem_S⟩ : c.S) ^ c.e ∈ Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩} := by
    have h : (⟨c.E, c.E_mem_S⟩ : c.S) - p = ⟨c.z, c.z_mem_S⟩ ^ c.e * c.unitSeriesS :=
      Subtype.ext (by simp [c.E_def])
    obtain ⟨v, hv⟩ := c.isUnit_unitSeriesS
    have h' : (⟨c.z, c.z_mem_S⟩ : c.S) ^ c.e = ((⟨c.E, c.E_mem_S⟩ : c.S) - p) * ↑v⁻¹ := by
      rw [h, ← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [h']
    exact Ideal.mul_mem_right _ _
      (sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  have hrad :
      IsLocalRing.maximalIdeal c.S ≤ (Ideal.span {(p : c.S), ⟨c.E, c.E_mem_S⟩}).radical := by
    rw [c.maximalIdeal_S, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.le_radical (Ideal.subset_span (by simp))
    · exact ⟨c.e, hzE⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (by rw [c.maximalIdeal_S]; exact Submodule.fg_span (Set.toFinite _))
  exact ⟨N * n, Submodule.smul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono hN n)⟩

variable (hϖ : c.uniformizer ≠ 0)

/-- The extension to `B⁺_max` of the `i`-th coordinate of `c.adicBasis`, viewed in `A_inf`. -/
noncomputable def extendedCoord (i : c.adicBasisIndex hϖ) : Module.End c.S (BMaxPlus p ε) :=
  c.extendToBMaxPlus hξ hE
    (Algebra.linearMap c.S (WittVector p (PreTilt A p)) ∘ₗ (c.adicBasis hϖ).coord i)

/-- On the image of `A_inf`, the extended coordinate is the coordinate. -/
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
theorem extendedCoord_mul (i : c.adicBasisIndex hϖ) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε)
    (x : BMaxPlus p ε) :
    c.extendedCoord hξ hE hϖ i (y * x) = y * c.extendedCoord hξ hE hϖ i x :=
  c.extendToBMaxPlus_mul hξ hE _ hy x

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
  calc c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) y
      = y * c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) 1 := by
        simp only [extendedCoord]
        rw [← c.extendToBMaxPlus_mul hξ hE _ hy 1, mul_one]
    _ = y := by rw [h₁, mul_one]

include hξ hE hϖ in
/-- The Frobenius of `B⁺_max` maps `S_B` into itself. -/
theorem frobenius_mem_SB {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    BMaxPlus.frobenius p ε y ∈ c.SB ε := by
  rw [← c.extendedCoord_oneIndex_eq_self hξ hE hϖ hy]
  refine c.ringHom_extendToBMaxPlus_mem_SB hξ hE (BMaxPlus.frobenius p ε) ?_ (fun a ↦ ?_) y
  · rintro _ ⟨x, rfl⟩
    exact ⟨AMax.frobenius p ε x, (BMaxPlus.frobenius_algebraMap p ε x).symm⟩
  · rw [BMaxPlus.frobenius_algebraMap_wittVector]
    have h := (c.SB ε).algebraMap_mem (c.frobenius ((c.adicBasis hϖ).coord (c.oneIndex hϖ) a))
    rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply] at h
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_ofSubsemiring_apply, WittVector.frobeniusEquiv_apply]
    rwa [coe_frobenius_apply] at h

/-- **Expansion in the extended coordinates.** For every `y ∈ B⁺_max` and `m`, for all large
enough finite sets `F` of indices, `y - ∑ i ∈ F, b i * extendedCoord i y` is `p ^ m` times an
element of the image of `A_max`. -/
theorem eventually_sub_sum_extendedCoord (y : BMaxPlus p ε) (m : ℕ) :
    ∀ᶠ F : Finset (c.adicBasisIndex hϖ) in Filter.atTop, ∃ w : AMax p ε,
      y - ∑ i ∈ F,
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ((c.adicBasis hϖ).b i) *
          c.extendedCoord hξ hE hϖ i y =
          (p : BMaxPlus p ε) ^ m * algebraMap (AMax p ε) (BMaxPlus p ε) w := by
  obtain ⟨K, a, w, hy⟩ := BMaxPlus.exists_natCast_pow_mul_eq_algebraMap_add_natCast_pow_mul p ε m y
  obtain ⟨N, hN⟩ := c.exists_maximalIdeal_pow_smul_le (K + m)
  filter_upwards [(c.adicBasis hϖ).eventually_sub_sum_mem a N] with F hF
  obtain ⟨x, hx⟩ := (c.exists_toAMaxₗ_eq_natCast_pow_smul_iff hξ hE (K + m) _).mpr (hN hF)
  choose v hv using fun i ↦ c.extendedCoord_mapsTo hξ hE hϖ i (Set.mem_range_self w)
  refine ⟨x + w - ∑ i ∈ F,
    algebraMap (WittVector p (PreTilt A p)) (AMax p ε) ((c.adicBasis hϖ).b i) * v i, ?_⟩
  have hext (i : c.adicBasisIndex hϖ) : (p : BMaxPlus p ε) ^ K * c.extendedCoord hξ hE hϖ i y =
      algebraMap c.S (BMaxPlus p ε) ((c.adicBasis hϖ).coord i a) +
        (p : BMaxPlus p ε) ^ (K + m) * algebraMap (AMax p ε) (BMaxPlus p ε) (v i) := by
    rw [← c.extendedCoord_mul hξ hE hϖ i (pow_mem (natCast_mem _ p) K), hy, map_add,
      c.extendedCoord_mul hξ hE hϖ i (pow_mem (natCast_mem _ p) (K + m)),
      c.extendedCoord_algebraMap, ← hv,
      IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply]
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

/-- Let `ν ∈ S` divide `ξ - p b`. For `y ∈ A_max` and `M : ℕ`, the extended coordinate at
`c.oneIndex` satisfies `p ^ M * extendedCoord oneIndex y = s + ν ^ M * w` with `s ∈ S` and
`w ∈ S_B`. -/
theorem exists_natCast_pow_mul_extendedCoord_eq_add (ν : c.S) {b : WittVector p (PreTilt A p)}
    (hν : (ν : WittVector p (PreTilt A p)) ∣ xi p ε - p * b) (y : AMax p ε) (M : ℕ) :
    ∃ s : c.S, ∃ w ∈ c.SB ε, (p : BMaxPlus p ε) ^ M *
        c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) (algebraMap (AMax p ε) (BMaxPlus p ε) y) =
      algebraMap c.S (BMaxPlus p ε) s + algebraMap c.S (BMaxPlus p ε) ν ^ M * w := by
  obtain ⟨a, x, hb⟩ := AMax.exists_natCast_pow_mul_eq_algebraMap_add p ε hν M y
  refine ⟨(c.adicBasis hϖ).coord (c.oneIndex hϖ) a,
    c.extendedCoord hξ hE hϖ (c.oneIndex hϖ) (algebraMap (AMax p ε) (BMaxPlus p ε) x),
    c.extendedCoord_mem_SB hξ hE hϖ _ _, ?_⟩
  have h := congrArg (algebraMap (AMax p ε) (BMaxPlus p ε)) hb
  simp only [map_add, map_mul, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply] at h
  have hν' : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) ν =
      algebraMap c.S (BMaxPlus p ε) ν := by
    rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply]
  rw [← c.extendedCoord_mul hξ hE hϖ _ (pow_mem (natCast_mem _ p) M), h, map_add,
    c.extendedCoord_algebraMap, hν',
    c.extendedCoord_mul hξ hE hϖ _ (pow_mem ((c.SB ε).algebraMap_mem ν) M)]
  simp only [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
    Algebra.algebraMap_ofSubsemiring_apply]

include hξ hE hϖ in
/-- For every `y ∈ S_B` and all large enough `m`, there are `w` in the Witt vectors of the constants
of the chart and `x ∈ S_B` with `p ^ m * y = w + z * x`. -/
theorem eventually_exists_natCast_pow_mul_eq_add_z_mul {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ w : WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      ∃ x ∈ c.SB ε, (p : BMaxPlus p ε) ^ m * y =
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z * x := by
  obtain ⟨⟨b, _, k, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (p : AMax p ε)) y
  obtain ⟨b', hb'⟩ : ∃ b' : WittVector p (PreTilt A p), c.z ∣ xi p ε - p * b' := by
    obtain ⟨u, hu⟩ := hE
    exact ⟨u, by rw [c.xi_sub_natCast_mul_eq_z_pow_mul hu]
                 exact dvd_mul_of_dvd_left (dvd_pow_self _ c.e_ne_zero) _⟩
  filter_upwards [Filter.Ioi_mem_atTop k] with m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨s, x, hx, h⟩ := c.exists_natCast_pow_mul_extendedCoord_eq_add hξ hE hϖ
    ⟨c.z, c.z_mem_S⟩ hb' ((p : AMax p ε) ^ n * b) 1
  obtain ⟨w, t, ht, hst⟩ := c.exists_eq_const_add_z_mul s.property
  have htB : algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) t ∈ c.SB ε := by
    have := (c.SB ε).algebraMap_mem (⟨t, ht⟩ : c.S)
    rwa [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply] at this
  refine ⟨w, algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) t + x, add_mem htB hx, ?_⟩
  have hyb : algebraMap (AMax p ε) (BMaxPlus p ε) ((p : AMax p ε) ^ n * b) =
      (p : BMaxPlus p ε) ^ (n + k) * y := by
    dsimp only at hb
    rw [map_mul, ← hb, map_pow, map_pow, map_natCast]
    ring
  have hs : algebraMap c.S (BMaxPlus p ε) s =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε)
          (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) +
        algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z *
          algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) t := by
    rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply, hst, map_add, map_mul]
  have hz : algebraMap c.S (BMaxPlus p ε) ⟨c.z, c.z_mem_S⟩ =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z := by
    rw [IsScalarTower.algebraMap_apply c.S (WittVector p (PreTilt A p)) (BMaxPlus p ε),
      Algebra.algebraMap_ofSubsemiring_apply]
  rw [hyb, c.extendedCoord_mul hξ hE hϖ _ (pow_mem (natCast_mem _ p) (n + k)),
    c.extendedCoord_oneIndex_eq_self hξ hE hϖ hy, hs, hz] at h
  linear_combination h

include hξ hE hϖ in
/-- Let `σ` be a ring endomorphism of `B⁺_max` induced by a ring endomorphism `σW` of `A_inf` that
fixes the Witt vectors of the constants of the chart and with `z ∣ σW z` (for instance a Galois
automorphism). Then `z` divides `σ y - y` for every `y ∈ S_B`. -/
theorem z_dvd_map_sub {σ : BMaxPlus p ε →+* BMaxPlus p ε}
    {σW : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p)}
    (hσ : ∀ a, σ (algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) a) =
      algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) (σW a))
    (hconst : ∀ w, σW (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype w)
    (hz : c.z ∣ σW c.z) {y : BMaxPlus p ε} (hy : y ∈ c.SB ε) :
    algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) c.z ∣ σ y - y := by
  obtain ⟨m, w, x, -, hm⟩ := (c.eventually_exists_natCast_pow_mul_eq_add_z_mul hξ hE hϖ hy).exists
  obtain ⟨r, hr⟩ := hz
  have h1 := congrArg σ hm
  rw [map_mul, map_pow, map_natCast, map_add, map_mul, hσ, hσ, hconst, hr, map_mul] at h1
  refine ((BMaxPlus.isUnit_natCast p ε).pow m).dvd_mul_left.mp
    ⟨algebraMap (WittVector p (PreTilt A p)) (BMaxPlus p ε) r * σ x - x, ?_⟩
  linear_combination h1 - hm

end TauCeti.Perfectoid.Chart
