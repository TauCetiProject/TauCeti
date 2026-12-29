/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.LocalizationAway
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Regular.Basic
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# Local detection of the image of the joint Taylor map

Let `R` be a ring that is torsion-free as a `ℤ`-module. By
`TauCeti.CycloCompletion.mem_range_iota_iff`, the image of the joint Taylor map `ι` over `R` is cut
out by the divisibility of integral linear combinations of the jet coordinates by the positive
integers `δ_N`. The same integral matrices serve over every ring. So if a family of ring
homomorphisms `φ_i : R → S_i` detects divisibility by positive integers, then a Taylor collection
`f` over `R` lies in the image of `ι` exactly when every `φ_i(f)` lies in the image of `ι` over
`S_i` (`TauCeti.CycloCompletion.mem_range_iota_iff_forall_of_dvd`).

There are two applications.

* The `p`-adic completions `R̂_p` of `R`, for all primes `p`, detect divisibility
  (`TauCeti.CycloCompletion.mem_range_iota_iff_forall_adicCompletion`). The completions at primes
  invertible in `R` are zero and impose no condition. The statement is also given for the additive
  Taylor expansions (`TauCeti.CycloCompletion.exists_forall_taylorAt_eq_iff_forall_adicCompletion`).
* Let `S` be a localization of `ℤ` away from an integer `Δ`, such as `ℤ[1/Δ]`. The ring
  homomorphisms `S → ℤ_p` (`IsLocalization.Away.toPadicInt`), for the primes `p` not dividing `Δ`,
  detect divisibility (`TauCeti.CycloCompletion.mem_range_iota_iff_forall_toPadicInt`). For
  `Δ = ±1` every prime is tested. For `Δ = 0` no prime is, and `S` is the zero ring.

## Main results

* `TauCeti.CycloCompletion.mem_range_iota_iff_forall_of_dvd`: detection along a family of ring
  homomorphisms that detects divisibility by positive integers.
* `TauCeti.CycloCompletion.mem_range_iota_iff_forall_adicCompletion`,
  `TauCeti.CycloCompletion.exists_forall_taylorAt_eq_iff_forall_adicCompletion`: detection in the
  `p`-adic completions, in the multiplicative and in the additive variable.
* `TauCeti.CycloCompletion.mem_range_iota_iff_forall_toPadicInt`: detection in the `ℤ_p`, for
  localizations of `ℤ`.
* `TauCeti.CycloCompletion.X_add_C_root_sub_one_dvd_of_forall_adicCompletion`: for `m ≠ 1`, and for
  `m = 1` if the series vanishes at `q = 1`, the divisibility of a power series in `q - ζ_m` by
  `q - 1` can be tested in the `p`-adic completions.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (318)–(319), p. 63, and §5.2, (332), p. 65.
-/

public section

open Ideal Polynomial

open scoped Matrix

namespace TauCeti.CycloCompletion

open IsLocalization.Away TaylorProduct

section Family

variable {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R] {f : TaylorProduct R}

/-- **Detection along a family of ring homomorphisms.** Let `R` be torsion-free as a `ℤ`-module, and
let `φ i : R →+* S i` be ring homomorphisms such that an element of `R` is divisible by a positive
integer as soon as all of its images are. A Taylor collection over `R` is the Taylor collection of
an element of the full cyclotomic completion of `R[q]` exactly when its image over every `S i` is
the Taylor collection of an element of the full cyclotomic completion of `(S i)[q]`. -/
theorem mem_range_iota_iff_forall_of_dvd {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    (φ : ∀ i, R →+* S i)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ a : R, (∀ i, (n : S i) ∣ φ i a) → (n : R) ∣ a) :
    f ∈ Set.range (iota R) ↔ ∀ i, TaylorProduct.map (φ i) f ∈ Set.range (iota (S i)) := by
  refine ⟨?_, fun hf ↦ mem_range_iota_iff.mpr fun N c ↦
    h _ (taylorAbsDet_pos N).ne' _ fun i ↦ ?_⟩
  · rintro ⟨x, rfl⟩ i
    exact ⟨_, iota_map _ x⟩
  -- Over `S i` the combinations of the jet coordinates of `ι(x)` are divisible by `δ_N`.
  obtain ⟨x, hx⟩ := hf i
  have key := congr($(taylorSignedAdjugate_mulVec_jet_iota N x) c)
  rw [hx, jet_map, Pi.smul_apply, smul_eq_mul] at key
  rw [RingHom.map_mulVec]
  exact ⟨_, by simpa [Function.comp_def, Matrix.map_map] using key⟩

/-- **Detection in the `p`-adic completions.** Let `R` be torsion-free as a `ℤ`-module. A Taylor
collection over `R` is the Taylor collection of an element of the full cyclotomic completion of
`R[q]` exactly when this holds over the `p`-adic completion of `R` for every prime `p`. -/
theorem mem_range_iota_iff_forall_adicCompletion :
    f ∈ Set.range (iota R) ↔ ∀ (p : ℕ) [Fact p.Prime],
      TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f ∈
        Set.range (iota (AdicCompletion (span {(p : R)}) R)) := by
  rw [mem_range_iota_iff_forall_of_dvd
    (fun p : {p : ℕ // p.Prime} ↦ algebraMap R (AdicCompletion (span {((p : ℕ) : R)}) R))
    fun n hn a ha ↦ (AdicCompletion.natCast_dvd_iff_forall_prime_dvd_algebraMap hn).mpr
      fun p hp ↦ ha ⟨p, hp⟩, Subtype.forall]
  exact forall_congr' fun p ↦ ⟨fun h hp ↦ h hp.out, fun h hp ↦ have := Fact.mk hp; h⟩

/-- **Detection in the `p`-adic completions, in the additive variable.** Let `R` be torsion-free as
a `ℤ`-module. A family over `R` consists of the additive Taylor expansions, at the universal roots
of all orders, of an element of the full cyclotomic completion of `R[q]` exactly when this holds
over the `p`-adic completion of `R` for every prime `p`. -/
theorem exists_forall_taylorAt_eq_iff_forall_adicCompletion :
    (∃ x : CycloCompletion R {n | 0 < n},
        ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic R R m) x = f m) ↔
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ x : CycloCompletion (AdicCompletion (span {(p : R)}) R) {n | 0 < n},
          ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic _ _ m) x =
            TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f m := by
  simp only [← multiplicativeCoordinates_mem_range_iota_iff, ← map_multiplicativeCoordinates]
  exact mem_range_iota_iff_forall_adicCompletion

omit [Module.IsTorsionFree ℤ R] in
private theorem X_add_C_root_sub_one (m : ℕ) :
    (PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 : PowerSeries _) =
      PowerSeries.X - PowerSeries.C (1 - AdjoinRoot.root (cyclotomic m R)) := by
  rw [map_sub, map_one]
  ring

/-- **Divisibility by `q - 1` is local.** Let `R` be torsion-free as a `ℤ`-module. A power series
over `R[X]/(Φ_m)` in the variable `q - ζ_m`, which vanishes at `q = 1` if `m = 1`, is divisible by
`q - 1` as soon as its image over the `p`-adic completion of `R` is, for every prime `p`. -/
theorem X_add_C_root_sub_one_dvd_of_forall_adicCompletion {m : ℕ}
    {f : PowerSeries (AdjoinRoot (cyclotomic m R))}
    (h1 : m = 1 → PowerSeries.constantCoeff f = 0)
    (h : ∀ p : Nat.Primes, PowerSeries.X + PowerSeries.C (AdjoinRoot.root _) - 1 ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap R (AdicCompletion (span {((p : ℕ) : R)}) R)) _ _
        (map_cyclotomic m _).symm.dvd) f) :
    PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic m R)) - 1 ∣ f := by
  obtain rfl | hm0 := eq_or_ne m 0
  · have : Subsingleton (AdjoinRoot (cyclotomic 0 R)) := by
      rw [cyclotomic_zero, AdjoinRoot, Ideal.span_singleton_one]
      infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain rfl | hm := eq_or_ne m 1
  · rw [root_adjoinRoot_cyclotomic_one, map_one, add_sub_cancel_right]
    exact PowerSeries.X_dvd_iff.2 (h1 rfl)
  -- For `m ≠ 1`, the element `1 - ζ_m` divides the integer `m`, and divisibility by a nonzero
  -- integer is local.
  let j (p : Nat.Primes) := AdjoinRoot.map
    (algebraMap R (AdicCompletion (span {((p : ℕ) : R)}) R)) _ _ (map_cyclotomic m _).symm.dvd
  have hj (p : Nat.Primes) : j p (1 - AdjoinRoot.root _) = 1 - AdjoinRoot.root _ := by simp [j]
  rw [X_add_C_root_sub_one]
  refine PowerSeries.X_sub_C_dvd_of_forall_X_sub_C_dvd_map j (fun p ↦ ?_) (fun b hb ↦ ?_) fun p ↦ ?_
  · have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) (p : ℕ) (R := R)
    rw [hj]
    exact ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot hm0).left.of_dvd
      (one_sub_root_adjoinRoot_cyclotomic_dvd _ hm)
  · -- If `m = (1 - ζ_m) d`, then `1 - ζ_m` divides `b` exactly when `m` divides `d b`.
    obtain ⟨d, hd⟩ := one_sub_root_adjoinRoot_cyclotomic_dvd R hm
    have hd' : IsLeftRegular d := ((cyclotomic.monic m R).isRegular_natCast_adjoinRoot
      hm0).left.of_dvd (Dvd.intro_left _ hd.symm)
    obtain ⟨c, hc⟩ := (AdjoinRoot.natCast_dvd_iff_forall_prime (a := d * b)
        (fun _ ↦ (map_cyclotomic m _).symm) hm0).2 fun p ↦ by
      rw [← map_natCast (j p), hd, map_mul, mul_comm, map_mul]
      exact mul_dvd_mul_left _ (hb p)
    exact ⟨c, hd' (by dsimp only; rw [hc, hd]; ring)⟩
  · rw [hj, ← X_add_C_root_sub_one]
    exact h p

end Family

variable {S : Type*} [CommRing S] [Algebra ℤ S]

/-- **Local detection of the image of the joint Taylor map.** Let `S` be a localization of `ℤ` away
from `Δ`. A Taylor collection over `S` is the Taylor collection of an element of the full cyclotomic
completion of `S[q]` exactly when its image over `ℤ_p` is the Taylor collection of an element of the
full cyclotomic completion of `ℤ_p[q]`, for every prime `p` not dividing `Δ`. -/
theorem mem_range_iota_iff_forall_toPadicInt (Δ : ℤ) [IsLocalization.Away Δ S]
    {f : TaylorProduct S} :
    f ∈ Set.range (iota S) ↔ ∀ (p : ℕ) [Fact p.Prime] (hp : ¬(p : ℤ) ∣ Δ),
      TaylorProduct.map (toPadicInt p hp : S →+* ℤ_[p]) f ∈ Set.range (iota ℤ_[p]) := by
  obtain rfl : ‹Algebra ℤ S› = Ring.toIntAlgebra S := Subsingleton.elim _ _
  have : Module.Flat ℤ S := IsLocalization.flat S (Submonoid.powers Δ)
  have (p : {p : ℕ // p.Prime ∧ ¬(p : ℤ) ∣ Δ}) : Fact (p : ℕ).Prime := ⟨p.property.left⟩
  rw [mem_range_iota_iff_forall_of_dvd
    (fun p : {p : ℕ // p.Prime ∧ ¬(p : ℤ) ∣ Δ} ↦
      (toPadicInt (p : ℕ) p.property.right : S →+* ℤ_[p]))
    fun n _ a ha ↦ (dvd_iff_forall_toPadicInt_dvd Δ).mpr
      fun p hp hpΔ ↦ by simpa using ha ⟨p, hp.out, hpΔ⟩]
  exact ⟨fun h p hp hpΔ ↦ h ⟨p, hp.out, hpΔ⟩, fun h p ↦ h p p.property.right⟩

end TauCeti.CycloCompletion
