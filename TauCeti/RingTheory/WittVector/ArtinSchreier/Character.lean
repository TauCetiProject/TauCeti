/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Quotient

import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Units
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The Artin–Schreier–Witt solution pairing

Let `F` be a field of characteristic `p` and `Ω` an algebraic closure of `F`. For `x ∈ W(F)`,
choose a Witt vector `y` over `Ω` with `℘ y = x`, where `℘ = F - 1` is the Artin–Schreier–Witt
operator; such a `y` exists because `℘` is onto over `Ω`. For an automorphism `σ` of `Ω` over
`F`, the difference `σ y - y` is killed by `℘`, so its first `n` coordinates lie in `𝔽_p`: at
length `n` it is the image of an integer `m`, well defined modulo `p ^ n`. The *solution pairing*
sends `σ` to `m ∈ ℤ/p^n`. It does not depend on the choice of `y`, it is a continuous
homomorphism for the Krull topology, and it vanishes for `x ∈ ℘ W(F) + ker (W(F) → W_n(F))`. So
it defines a homomorphism

```text
Q_n(F) → Hom_cont(Gal(Ω/F), ℤ/p^n)
```

on the Artin–Schreier–Witt group of length `n`, and we prove that this homomorphism is injective.
If every `σ` fixes the first `n` coordinates of `y`, these coordinates lie in `F`: one at a time,
after subtracting the vector over `F` already found, the next coordinate of the difference is a
root of a separable Artin–Schreier polynomial `X ^ p - X - c` over `F`, and is fixed by every
automorphism of the normal extension `Ω / F`. Only the length-`n` equation
`℘ y ≡ x` is used, so `y` may be any solution at length `n`.

Artin–Schreier–Witt duality states that the homomorphism is also surjective, so that `Q_n(F)`
classifies the cyclic extensions of `F` of degree dividing `p ^ n`; the pairing here is
normalized as in that statement, by `σ ↦ σ y - y` rather than its negative.

The same pairing, without the topology, is `TauCeti.aswQuotient.character` in
`TauCeti.RingTheory.WittVector.ArtinSchreier.Galois`, for a separably closed `Ω` and with
injectivity for Galois `Ω / F`. The version here records continuity for the Krull topology and
proves injectivity for an algebraic closure, which need not be separable over `F`.

## Main definitions

* `TauCeti.aswQuotient.continuousCharacter Ω`: the solution pairing
  `Q_n(F) →+ Hom_cont(Gal(Ω/F), ℤ/p^n)`, for an algebraic closure `Ω` of `F`.

## Main results

* `TauCeti.exists_truncate_map_sub_eq_intCast`: for a solution `y` of `℘ y ≡ x` at length `n`
  and an automorphism `σ` of `Ω` over `F`, the difference `σ y - y` is an integer at length `n`.
* `TauCeti.exists_truncate_map_eq_of_forall_truncate_map_eq`: over a normal extension `Ω / F`, a
  solution of `℘ y ≡ x` at length `n` whose first `n` coordinates are fixed by every
  automorphism comes from `F` at length `n`.
* `TauCeti.aswQuotient.continuousCharacter_mk_apply`: the value of the pairing at `σ` is the
  integer `σ y - y`, for any solution `y` at length `n`.
* `TauCeti.aswQuotient.continuousCharacter_injective`: the solution pairing is injective.

## References

* M. Kosters and D. Wan, *On the arithmetic of ℤ_p-extensions*, §3 (Theorem 3.4 and its
  proof).
-/

public section

noncomputable section

namespace TauCeti

local notation "𝕎" => _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {F Ω : Type*} [Field F] [CharP F p] [Field Ω] [Algebra F Ω]

/-- Let `y` be a Witt vector over `Ω` solving `℘ y = x` at length `n`, for some `x` over `F`.
For every automorphism `σ` of `Ω` over `F`, the difference `σ y - y` agrees at length `n` with an
integer. -/
theorem exists_truncate_map_sub_eq_intCast {n : ℕ} {x : 𝕎 p F} {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (σ : Ω ≃ₐ[F] Ω) :
    ∃ m : ℤ, _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y - y) =
      _root_.WittVector.truncate n (m : 𝕎 p Ω) := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have h : _root_.WittVector.truncate n
      (artinSchreierWitt p Ω (_root_.WittVector.map (σ : Ω →+* Ω) y - y)) = 0 := by
    rw [map_sub, ← map_artinSchreierWitt, map_sub,
      ← TruncatedWittVector.map_wittVector_truncate, hy,
      TruncatedWittVector.map_wittVector_truncate, _root_.WittVector.map_map_algebraMap, sub_self]
  rw [← truncatedArtinSchreierWitt_wittVector_truncate, ← AddMonoidHom.mem_ker,
    ker_truncatedArtinSchreierWitt] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [← hm, map_intCast, Int.coe_castAddHom]⟩

/-- Two solutions of `℘ y ≡ x` at length `n` give the same difference `σ y - y` at length `n`:
they differ by a vector killed by `℘` at length `n`, which is an integer and so is fixed by
`σ`. -/
private theorem truncate_map_sub_eq {n : ℕ} {y y' : 𝕎 p Ω}
    (h : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (artinSchreierWitt p Ω y'))
    (σ : Ω ≃ₐ[F] Ω) :
    _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y - y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y' - y') := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have h0 : truncatedArtinSchreierWitt p n Ω (_root_.WittVector.truncate n (y - y')) = 0 := by
    rw [truncatedArtinSchreierWitt_wittVector_truncate, map_sub, map_sub, h, sub_self]
  rw [← AddMonoidHom.mem_ker, ker_truncatedArtinSchreierWitt] at h0
  obtain ⟨m, hm⟩ := h0
  rw [Int.coe_castAddHom] at hm
  have key : _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) (y - y')) =
      _root_.WittVector.truncate n (y - y') := by
    rw [← TruncatedWittVector.map_wittVector_truncate, ← hm, map_intCast]
  simp only [map_sub] at key ⊢
  linear_combination key

section Descent

variable [Normal F Ω]

/-- One step of the descent: if a solution `y` of `℘ y ≡ x` at length `n` has Galois-invariant
first `n` coordinates and agrees with a vector over `F` below `k < n`, then it agrees with a
vector over `F` below `k + 1`. Writing `y - z = V^k e`, the coordinate `e₀` is Galois-invariant
and a root of `X ^ p - X - c` for the `k`-th coordinate `c` of `x - ℘ z`, so it lies in `F`. -/
private theorem exists_truncate_succ_map_eq {n k : ℕ} {x : 𝕎 p F} {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (hσ : ∀ σ : Ω ≃ₐ[F] Ω, _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y) =
      _root_.WittVector.truncate n y)
    (hk : k < n) {z : 𝕎 p F}
    (hz : _root_.WittVector.truncate k (_root_.WittVector.map (algebraMap F Ω) z) =
      _root_.WittVector.truncate k y) :
    ∃ z' : 𝕎 p F, _root_.WittVector.truncate (k + 1)
      (_root_.WittVector.map (algebraMap F Ω) z') = _root_.WittVector.truncate (k + 1) y := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  set d := y - _root_.WittVector.map (algebraMap F Ω) z with hd_def
  -- `d` vanishes below `k`, so it is `V^k e`.
  have hd : ∀ i < k, d.coeff i = 0 :=
    (_root_.WittVector.mem_ker_truncate k d).1 (by rw [RingHom.mem_ker, map_sub, hz, sub_self])
  set e := d.shift k
  have hde : d = _root_.WittVector.verschiebung^[k] e :=
    _root_.WittVector.eq_iterate_verschiebung hd
  have he₀ : e.coeff 0 = d.coeff k := by
    rw [hde, _root_.WittVector.iterate_verschiebung_coeff_self]
  -- The `k`-th coordinate of `℘ d` is `e₀ ^ p - e₀`, and it lies in `F`.
  have hpoly : e.coeff 0 ^ p - e.coeff 0 =
      algebraMap F Ω ((x - artinSchreierWitt p F z).coeff k) := by
    have h : _root_.WittVector.truncate n (artinSchreierWitt p Ω d) = _root_.WittVector.truncate n
        (_root_.WittVector.map (algebraMap F Ω) (x - artinSchreierWitt p F z)) := by
      simp only [hd_def, map_sub, hy, map_artinSchreierWitt]
    have hc := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simp only [_root_.WittVector.coeff_truncate, _root_.WittVector.map_coeff] at hc
    rw [← hc, hde, coeff_artinSchreierWitt_iterate_verschiebung]
  -- `e₀` is fixed by every automorphism of `Ω` over `F`.
  have hfix (σ : Ω ≃ₐ[F] Ω) : σ (e.coeff 0) = e.coeff 0 := by
    have h : _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) d) =
        _root_.WittVector.truncate n d := by
      rw [hd_def, map_sub, _root_.WittVector.map_map_algebraMap, map_sub, hσ, map_sub]
    have hc := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simp only [_root_.WittVector.coeff_truncate, _root_.WittVector.map_coeff] at hc
    rw [he₀]
    exact hc
  -- So `e₀` lies in `F`, and correcting `z` by `V^k [e₀]` gives agreement below `k + 1`.
  obtain ⟨c, hc⟩ := ArtinSchreier.mem_range_algebraMap_of_fixed hpoly hfix
  refine ⟨z + _root_.WittVector.verschiebung^[k] (_root_.WittVector.teichmuller p c),
    (sub_eq_zero.1 ?_).symm⟩
  have hmap : _root_.WittVector.map (algebraMap F Ω)
      (_root_.WittVector.verschiebung^[k] (_root_.WittVector.teichmuller p c)) =
      _root_.WittVector.verschiebung^[k] (_root_.WittVector.teichmuller p (e.coeff 0)) := by
    rw [_root_.WittVector.map_iterate_verschiebung, _root_.WittVector.map_teichmuller, hc]
  have hy' : y - _root_.WittVector.map (algebraMap F Ω)
      (z + _root_.WittVector.verschiebung^[k] (_root_.WittVector.teichmuller p c)) =
      _root_.WittVector.verschiebung^[k] (e - _root_.WittVector.teichmuller p (e.coeff 0)) := by
    rw [map_add, hmap, ← sub_sub, ← hd_def, hde, iterate_map_sub]
  rw [← map_sub, hy', ← RingHom.mem_ker, _root_.WittVector.mem_ker_truncate]
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact _root_.WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  · rw [_root_.WittVector.iterate_verschiebung_coeff_self, _root_.WittVector.sub_coeff_zero,
      _root_.WittVector.teichmuller_coeff_zero, sub_self]

/-- **Galois descent for solutions of the Artin–Schreier–Witt equation.** Let `Ω / F` be a
normal extension and `y` a Witt vector over `Ω` solving `℘ y = x` at length `n`, for some `x`
over `F`. If every automorphism of `Ω` over `F` fixes the first `n` coordinates of `y`, then
these coordinates are those of a Witt vector over `F`. -/
theorem exists_truncate_map_eq_of_forall_truncate_map_eq {n : ℕ} {x : 𝕎 p F} {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (hσ : ∀ σ : Ω ≃ₐ[F] Ω, _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y) =
      _root_.WittVector.truncate n y) :
    ∃ z : 𝕎 p F, _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) z) =
      _root_.WittVector.truncate n y := by
  suffices ∀ k ≤ n, ∃ z : 𝕎 p F, _root_.WittVector.truncate k
      (_root_.WittVector.map (algebraMap F Ω) z) = _root_.WittVector.truncate k y from
    this n le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨0, TruncatedWittVector.ext fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih (Nat.le_of_succ_le hk)
    exact exists_truncate_succ_map_eq hy hσ hk hz

end Descent

namespace aswQuotient

section Character

variable [IsAlgClosure F Ω]

/-- A solution over `Ω` of the Artin–Schreier–Witt equation `℘ y = x`. -/
private def solution (x : 𝕎 p F) : 𝕎 p Ω := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  exact (artinSchreierWitt_surjective (_root_.WittVector.map (algebraMap F Ω) x)).choose

private theorem truncate_artinSchreierWitt_solution (n : ℕ) (x : 𝕎 p F) :
    _root_.WittVector.truncate n (artinSchreierWitt p Ω (solution x)) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x) := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  exact congrArg _
    (artinSchreierWitt_surjective (_root_.WittVector.map (algebraMap F Ω) x)).choose_spec

variable (Ω) in
/-- The value at `σ` of the solution pairing of `x` at length `n`. -/
private def pairingValue (n : ℕ) (x : 𝕎 p F) (σ : Ω ≃ₐ[F] Ω) : ZMod (p ^ n) :=
  ((exists_truncate_map_sub_eq_intCast (truncate_artinSchreierWitt_solution (Ω := Ω) n x)
    σ).choose : ZMod (p ^ n))

/-- The solution pairing is computed by any solution at length `n`. -/
private theorem pairingValue_eq {n : ℕ} {x : 𝕎 p F} {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (σ : Ω ≃ₐ[F] Ω) {m : ℤ}
    (hm : _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y - y) =
      _root_.WittVector.truncate n (m : 𝕎 p Ω)) :
    pairingValue Ω n x σ = m := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have h := (truncate_map_sub_eq ((truncate_artinSchreierWitt_solution n x).trans hy.symm)
    σ).symm.trans (exists_truncate_map_sub_eq_intCast
      (truncate_artinSchreierWitt_solution (Ω := Ω) n x) σ).choose_spec
  rw [hm, map_intCast, map_intCast,
    CharP.intCast_eq_intCast (TruncatedWittVector p n Ω) (p ^ n)] at h
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast h)).symm

/-- The solution pairing vanishes at `σ` exactly when `σ` fixes the first `n` coordinates of a
solution at length `n`. -/
private theorem pairingValue_eq_zero_iff {n : ℕ} {x : 𝕎 p F} {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (σ : Ω ≃ₐ[F] Ω) :
    pairingValue Ω n x σ = 0 ↔
      _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y) =
        _root_.WittVector.truncate n y := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  obtain ⟨m, hm⟩ := exists_truncate_map_sub_eq_intCast hy σ
  rw [pairingValue_eq hy σ hm, ZMod.intCast_zmod_eq_zero_iff_dvd, ← sub_eq_zero, ← map_sub, hm,
    map_intCast, CharP.intCast_eq_zero_iff (TruncatedWittVector p n Ω) (p ^ n)]

variable (Ω) in
/-- The solution pairing of `x` at length `n`, as a homomorphism on `Gal(Ω/F)`. -/
private def pairing (n : ℕ) (x : 𝕎 p F) : (Ω ≃ₐ[F] Ω) →* Multiplicative (ZMod (p ^ n)) where
  toFun σ := Multiplicative.ofAdd (pairingValue Ω n x σ)
  map_one' := by
    have h1 : _root_.WittVector.map ((1 : Ω ≃ₐ[F] Ω) : Ω →+* Ω) (solution x) = solution x :=
      _root_.WittVector.ext fun i ↦ by
        rw [_root_.WittVector.map_coeff, RingHom.coe_coe, AlgEquiv.one_apply]
    rw [ofAdd_eq_one, pairingValue_eq_zero_iff (truncate_artinSchreierWitt_solution n x), h1]
  map_mul' σ τ := by
    have hs := truncate_artinSchreierWitt_solution (Ω := Ω) n x
    obtain ⟨a, ha⟩ := exists_truncate_map_sub_eq_intCast hs σ
    obtain ⟨b, hb⟩ := exists_truncate_map_sub_eq_intCast hs τ
    -- `σ τ y - y = σ (τ y - y) + (σ y - y)`, and `σ` fixes the integer `τ y - y`.
    have hb' := congrArg (TruncatedWittVector.map n (σ : Ω →+* Ω)) hb
    rw [TruncatedWittVector.map_wittVector_truncate, TruncatedWittVector.map_wittVector_truncate,
      map_intCast] at hb'
    have hcomp : ((σ * τ : Ω ≃ₐ[F] Ω) : Ω →+* Ω) = (σ : Ω →+* Ω).comp (τ : Ω →+* Ω) :=
      RingHom.ext fun _ ↦ by simp only [RingHom.coe_coe, AlgEquiv.mul_apply, RingHom.comp_apply]
    have hστ : _root_.WittVector.map ((σ * τ : Ω ≃ₐ[F] Ω) : Ω →+* Ω) (solution x) -
        solution x = _root_.WittVector.map (σ : Ω →+* Ω)
          (_root_.WittVector.map (τ : Ω →+* Ω) (solution x) - solution x) +
          (_root_.WittVector.map (σ : Ω →+* Ω) (solution x) - solution x) := by
      rw [hcomp, _root_.WittVector.map_comp, RingHom.comp_apply, map_sub, sub_add_sub_cancel]
    have hστm : _root_.WittVector.truncate n
        (_root_.WittVector.map ((σ * τ : Ω ≃ₐ[F] Ω) : Ω →+* Ω) (solution x) - solution x) =
        _root_.WittVector.truncate n ((b + a : ℤ) : 𝕎 p Ω) := by
      rw [hστ, map_add, hb', ha, ← map_add, Int.cast_add]
    rw [← ofAdd_add, pairingValue_eq hs σ ha, pairingValue_eq hs τ hb,
      pairingValue_eq hs (σ * τ) hστm, Int.cast_add, add_comm]

private theorem pairing_apply (n : ℕ) (x : 𝕎 p F) (σ : Ω ≃ₐ[F] Ω) :
    pairing Ω n x σ = Multiplicative.ofAdd (pairingValue Ω n x σ) :=
  (rfl)

/-- The solution pairing is trivial on the automorphisms fixing the first `n` coordinates of a
solution, which form an open subgroup; so it is continuous for the Krull topology. -/
private theorem continuous_pairing (n : ℕ) (x : 𝕎 p F) : Continuous (pairing Ω n x) := by
  have hs := truncate_artinSchreierWitt_solution (Ω := Ω) n x
  let E := IntermediateField.adjoin F (Set.range fun i : Fin n ↦ (solution (Ω := Ω) x).coeff i)
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin fun w _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := F) w).isIntegral
  refine (pairing Ω n x).continuous_of_isOpen_ker
    (Subgroup.isOpen_mono (fun σ hσ ↦ ?_) E.fixingSubgroup_isOpen)
  have hfix : _root_.WittVector.truncate n
      (_root_.WittVector.map (σ : Ω →+* Ω) (solution x)) =
      _root_.WittVector.truncate n (solution x) := TruncatedWittVector.ext fun i ↦ by
    rw [_root_.WittVector.coeff_truncate, _root_.WittVector.coeff_truncate,
      _root_.WittVector.map_coeff]
    exact (mem_fixingSubgroup_iff _).1 hσ _ (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)
  rw [MonoidHom.mem_ker, pairing_apply, ofAdd_eq_one, pairingValue_eq_zero_iff hs, hfix]

variable (Ω) in
/-- The solution pairing on `W(F)`, before passing to the quotient `Q_n(F)`. -/
private def characterHom (n : ℕ) :
    𝕎 p F →+ Additive ((Ω ≃ₐ[F] Ω) →ₜ* Multiplicative (ZMod (p ^ n))) where
  toFun x := Additive.ofMul ⟨pairing Ω n x, continuous_pairing n x⟩
  map_zero' := by
    rw [ofMul_eq_zero]
    refine ContinuousMonoidHom.ext fun σ ↦ ?_
    rw [ContinuousMonoidHom.coe_mk, pairing_apply, _root_.one_apply, ofAdd_eq_one,
      pairingValue_eq_zero_iff (y := 0) (by simp), map_zero]
  map_add' x x' := by
    rw [← ofMul_mul]
    congr 1
    refine ContinuousMonoidHom.ext fun σ ↦ ?_
    have hs := truncate_artinSchreierWitt_solution (Ω := Ω) n x
    have hs' := truncate_artinSchreierWitt_solution (Ω := Ω) n x'
    obtain ⟨a, ha⟩ := exists_truncate_map_sub_eq_intCast hs σ
    obtain ⟨b, hb⟩ := exists_truncate_map_sub_eq_intCast hs' σ
    have hss : _root_.WittVector.truncate n (artinSchreierWitt p Ω (solution x + solution x')) =
        _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) (x + x')) := by
      rw [map_add, map_add, hs, hs', map_add, map_add]
    have hm : _root_.WittVector.truncate n
        (_root_.WittVector.map (σ : Ω →+* Ω) (solution x + solution x') -
          (solution x + solution x')) = _root_.WittVector.truncate n ((a + b : ℤ) : 𝕎 p Ω) := by
      simp only [add_sub_add_comm, map_add, ha, hb, Int.cast_add]
    rw [ContinuousMonoidHom.coe_mk, _root_.mul_apply, ContinuousMonoidHom.coe_mk,
      ContinuousMonoidHom.coe_mk, pairing_apply, pairing_apply, pairing_apply, ← ofAdd_add,
      pairingValue_eq hs σ ha, pairingValue_eq hs' σ hb, pairingValue_eq hss σ hm, Int.cast_add]

private theorem characterHom_apply (n : ℕ) (x : 𝕎 p F) (σ : Ω ≃ₐ[F] Ω) :
    Additive.toMul (characterHom Ω n x) σ = Multiplicative.ofAdd (pairingValue Ω n x σ) :=
  (rfl)

variable (Ω) in
/-- The **Artin–Schreier–Witt solution pairing** of length `n`, for an algebraic closure `Ω` of
a field `F` of characteristic `p`: the class of `x` in `Q_n(F)` goes to the continuous character
of `Gal(Ω/F)` with values in `ℤ/p^n` sending `σ` to `σ y - y`, for any `y` over `Ω` with
`℘ y = x` at length `n` (`TauCeti.aswQuotient.continuousCharacter_mk_apply`). It is injective
(`TauCeti.aswQuotient.continuousCharacter_injective`). -/
def continuousCharacter {n : ℕ} :
    aswQuotient p F n →+ Additive ((Ω ≃ₐ[F] Ω) →ₜ* Multiplicative (ZMod (p ^ n))) :=
  QuotientAddGroup.lift _ (characterHom Ω n) fun x hx ↦ by
    obtain ⟨z, hz⟩ := (mem_range_sup_ker_iff x).1 hx
    have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
    have hy : _root_.WittVector.truncate n
        (artinSchreierWitt p Ω (_root_.WittVector.map (algebraMap F Ω) z)) =
        _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x) := by
      rw [← map_artinSchreierWitt, ← TruncatedWittVector.map_wittVector_truncate, hz,
        TruncatedWittVector.map_wittVector_truncate]
    rw [AddMonoidHom.mem_ker, ← ofMul_toMul (characterHom Ω n x), ofMul_eq_zero]
    refine ContinuousMonoidHom.ext fun σ ↦ ?_
    rw [characterHom_apply, _root_.one_apply, ofAdd_eq_one, pairingValue_eq_zero_iff hy,
      _root_.WittVector.map_map_algebraMap]

/-- The solution pairing at `σ` of the class of `x` is the integer `σ y - y` modulo `p ^ n`,
for any Witt vector `y` over `Ω` solving `℘ y = x` at length `n`. Such an integer exists by
`TauCeti.exists_truncate_map_sub_eq_intCast`. -/
theorem continuousCharacter_mk_apply {n : ℕ} (x : 𝕎 p F) {y : 𝕎 p Ω}
    (hy : _root_.WittVector.truncate n (artinSchreierWitt p Ω y) =
      _root_.WittVector.truncate n (_root_.WittVector.map (algebraMap F Ω) x))
    (σ : Ω ≃ₐ[F] Ω) {m : ℤ}
    (hm : _root_.WittVector.truncate n (_root_.WittVector.map (σ : Ω →+* Ω) y - y) =
      _root_.WittVector.truncate n (m : 𝕎 p Ω)) :
    Multiplicative.toAdd
      (Additive.toMul (continuousCharacter Ω (QuotientAddGroup.mk x : aswQuotient p F n)) σ) =
        m := by
  rw [continuousCharacter, QuotientAddGroup.lift_mk, characterHom_apply, toAdd_ofAdd,
    pairingValue_eq hy σ hm]

/-- The **Artin–Schreier–Witt solution pairing is injective**: a class in `Q_n(F)` whose
character on `Gal(Ω/F)` is trivial is zero. -/
theorem continuousCharacter_injective {n : ℕ} :
    Function.Injective (continuousCharacter Ω : aswQuotient p F n →+ _) := by
  have := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using QuotientAddGroup.induction_on with | H x =>
  have hs := truncate_artinSchreierWitt_solution (Ω := Ω) n x
  -- Every automorphism fixes the first `n` coordinates of the solution.
  have hfix (σ : Ω ≃ₐ[F] Ω) : _root_.WittVector.truncate n
      (_root_.WittVector.map (σ : Ω →+* Ω) (solution x)) =
      _root_.WittVector.truncate n (solution x) := by
    have h0 : Multiplicative.toAdd
        (Additive.toMul (continuousCharacter Ω (QuotientAddGroup.mk x : aswQuotient p F n)) σ) =
          0 := by
      rw [ha, toMul_zero, _root_.one_apply, toAdd_one]
    rwa [continuousCharacter, QuotientAddGroup.lift_mk, characterHom_apply, toAdd_ofAdd,
      pairingValue_eq_zero_iff hs] at h0
  -- So the solution comes from `F` at length `n`, and `x` lies in `℘ W(F)` at length `n`.
  obtain ⟨z, hz⟩ := exists_truncate_map_eq_of_forall_truncate_map_eq hs hfix
  refine (mk_eq_zero_iff x).2 ⟨z, TruncatedWittVector.map_injective n (algebraMap F Ω)
    (algebraMap F Ω).injective ?_⟩
  rw [TruncatedWittVector.map_wittVector_truncate, TruncatedWittVector.map_wittVector_truncate,
    map_artinSchreierWitt, ← truncatedArtinSchreierWitt_wittVector_truncate, hz,
    truncatedArtinSchreierWitt_wittVector_truncate, hs]

end Character

end aswQuotient

end TauCeti
