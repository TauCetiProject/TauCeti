/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Perfect.Basic

/-!
# Power torsion in the tilt

Let `A` be a `p`-adically complete ring in which `p` is not a unit, let `ϖ : A`, and let `t` be an
element of the tilt `A♭ = PreTilt A p` whose sharp `t♯` is a unit multiple of `ϖ`. This file
compares the `t`-power torsion `A♭[t^∞]` with the `ϖ`-power torsion `A[ϖ^∞]`.

## Main results

* `PreTilt.ker_map_eq_torsionBy`: let `A` be reduced, `B` `p`-adically separated and `t : A♭`. If
  `t♯` kills the kernel of `f : A →+* B` and `f (t♯)` is regular, the kernel of `A♭ → B♭` is the
  annihilator of `t`.
* `PreTilt.ker_map_mk_torsion'_powers`: if `A` is reduced and `p` stays a nonunit modulo `A[ϖ^∞]`,
  the kernel of `A♭ → (A ⧸ A[ϖ^∞])♭` is `A♭[t^∞]`.
* `PreTilt.torsion'_powers_le_comap_map`: if a ring homomorphism from `A` to a reduced `p`-adically
  complete ring `A'` maps `A[ϖ^∞]` into `A'[ϖ'^∞]`, its tilt maps `A♭[t^∞]` into `A'♭[t'^∞]`.
-/

public section

open Ideal

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {t : PreTilt A p} {ϖ : A}

/-- **The kernel of a tilted map with regular image.** Let `A` be a reduced `p`-adically complete
ring, `B` a `p`-adically separated ring, `f : A →+* B` and `t : A♭`. If the sharp `t♯` kills the
kernel of `f` and `f (t♯)` is regular, then the kernel of the map of tilts `A♭ → B♭` is the
annihilator of `t`. -/
theorem ker_map_eq_torsionBy [IsReduced A] {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)]
    [IsHausdorff (span {(p : B)}) B] {f : A →+* B} (hker : ∀ a, f a = 0 → t.untilt * a = 0)
    (hreg : IsLeftRegular (f t.untilt)) :
    RingHom.ker (map p f) = Submodule.torsionBy (PreTilt A p) (PreTilt A p) t := by
  have : IsReduced (PreTilt A p) := TauCeti.isReduced_of_perfectRing _ p
  ext x
  rw [Submodule.mem_torsionBy_iff, smul_eq_mul, RingHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ext fun n ↦ ?_⟩
  · rw [← untilt_eq_zero_iff, map_mul]
    refine hker _ ?_
    simpa using apply_untilt_eq_of_map_eq (v := (0 : PreTilt A p)) (g := f)
      (hx.trans (map_zero _).symm)
  · -- `t` also kills the `p ^ n`-th root `y` of `x`, because the tilt is reduced.
    set y := (frobeniusEquiv (PreTilt A p) p).symm^[n] x with hy
    have hty : t * y = 0 := TauCeti.mul_eq_zero_of_mul_pow_eq_zero (k := p ^ n) <| by
      rw [hy, iterate_frobeniusEquiv_symm_pow_p_pow, hx]
    have hfy : f y.untilt = 0 := hreg.mul_left_eq_zero_iff.mp <| by
      rw [← map_mul, ← map_mul, hty, untilt_zero, map_zero]
    simp only [coeff_map, coeff_eq_mk_untilt_iterate, ModP.map_mk, ← hy, hfy, map_zero]

/-- **The kernel of the tilted projection to the torsion-free quotient.** Let `A` be a reduced
`p`-adically complete ring, and let `t : A♭` have sharp `t♯` associated to `ϖ`. If `p` is not a
unit in `A ⧸ A[ϖ^∞]`, the kernel of the map of tilts `A♭ → (A ⧸ A[ϖ^∞])♭` is the ideal `A♭[t^∞]`
of elements killed by a power of `t`. -/
theorem ker_map_mk_torsion'_powers [IsReduced A] (ht : Associated t.untilt ϖ)
    [Fact ¬IsUnit (p : A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ))] :
    RingHom.ker (map p (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)))) =
      Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t) := by
  have : IsReduced (PreTilt A p) := TauCeti.isReduced_of_perfectRing _ p
  have hT := Submodule.torsion'_powers_eq_torsionBy_of_isReduced ϖ
  -- Multiplication by `ϖ` embeds `A ⧸ A[ϖ^∞]` in `A`, so the quotient is `p`-adically separated.
  have hker : Submodule.torsion' A A (Submonoid.powers ϖ) =
      LinearMap.ker (LinearMap.lsmul A A ϖ) :=
    hT.trans (Submodule.torsionBy_eq_ker_lsmul ϖ)
  have : IsHausdorff (span {(p : A)}) (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) :=
    .of_injective _ (Submodule.liftQ _ _ hker.le) (LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot _ _ _ hker.ge))
  have := (IsHausdorff.span_natCast_iff
    (S := A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) p).mp this
  -- `t♯` kills `A[ϖ^∞]`, and it is regular on the quotient because `A` is reduced.
  have hkill (a : A) (ha : ϖ * a = 0) : t.untilt * a = 0 := (ht.mul_right a).eq_zero_iff.mpr ha
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced t]
  refine ker_map_eq_torsionBy (fun a ha ↦ hkill a ?_) ?_
  · rwa [Ideal.Quotient.eq_zero_iff_mem, hT, Submodule.mem_torsionBy_self_iff] at ha
  · refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun b hb ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hT, Submodule.mem_torsionBy_self_iff] at hb
    rw [Ideal.Quotient.eq_zero_iff_mem, hT, Submodule.mem_torsionBy_self_iff]
    have h : ϖ * (ϖ * a) = 0 := by
      refine (ht.mul_right (ϖ * a)).eq_zero_iff.mp ?_
      rwa [mul_left_comm]
    rw [mul_comm]
    exact TauCeti.mul_eq_zero_of_mul_pow_eq_zero (k := 2) (by rw [mul_comm, sq, mul_assoc, h])

/-- **The tilt of a ring homomorphism preserves power torsion.** Let `A` and `A'` be `p`-adically
complete rings in which `p` is not a unit, with `A'` reduced, and let `t : A♭` and `t' : A'♭` have
sharps associated to `ϖ` and `ϖ'`. If a ring homomorphism `f : A →+* A'` maps `A[ϖ^∞]` into
`A'[ϖ'^∞]`, then its tilt maps `A♭[t^∞]` into `A'♭[t'^∞]`. -/
theorem torsion'_powers_le_comap_map {A' : Type*} [CommRing A'] [Fact ¬IsUnit (p : A')]
    [IsReduced A'] [IsAdicComplete (span {(p : A')}) A'] {t' : PreTilt A' p} {ϖ' : A'}
    (ht : Associated t.untilt ϖ) (ht' : Associated t'.untilt ϖ') {f : A →+* A'}
    (hf : Submodule.torsion' A A (Submonoid.powers ϖ) ≤
      Ideal.comap f (Submodule.torsion' A' A' (Submonoid.powers ϖ'))) :
    Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t) ≤
      Ideal.comap (map p f)
        (Submodule.torsion' (PreTilt A' p) (PreTilt A' p) (Submonoid.powers t')) := by
  intro x hx'
  obtain ⟨n, hn⟩ := Submodule.mem_torsion'_powers_iff.mp hx'
  rw [smul_eq_mul] at hn
  -- The sharp map is multiplicative, so it carries the power torsion of `A♭` into that of `A`.
  have hx : ϖ ^ n * x.untilt = 0 := by
    rw [← ((ht.pow_pow (n := n)).mul_right x.untilt).eq_zero_iff, ← map_pow, ← map_mul, hn,
      untilt_zero]
  obtain ⟨m, hm⟩ := Submodule.mem_torsion'_powers_iff.mp
    (Ideal.mem_comap.mp (hf (Submodule.mem_torsion'_powers_iff.mpr ⟨n, hx⟩)))
  rw [smul_eq_mul] at hm
  -- The sharp map of `A'` detects zero, because `A'` is reduced.
  have hy : t' ^ m * map p f x = 0 := by
    rw [← untilt_eq_zero_iff, map_mul, map_pow, untilt_natural]
    exact ((ht'.pow_pow (n := m)).mul_right _).eq_zero_iff.mpr hm
  exact Ideal.mem_comap.mpr (Submodule.mem_torsion'_powers_iff.mpr ⟨m, hy⟩)

end PreTilt
