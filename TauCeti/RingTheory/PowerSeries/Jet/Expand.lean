/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Jet.Basic

/-!
# Power substitution between finite jets

`PowerSeries.jetExpand` descends Mathlib's `PowerSeries.expand` along the jet projections.
For positive `n`, substitution of `X ^ n` sends the relation `X ^ M = 0` to `X ^ (n * M) = 0`,
so the target can retain up to `n * M` coefficients. In particular a jet through degree `N / n`
suffices to compute the substituted series through degree `N`. This is the substitution
used for Verschiebung on truncated big Witt vectors.
-/

public section

open scoped Polynomial

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] {L M N : ℕ}

/-- Substitution of `X ^ n` from `R[X]/(X ^ M)` to `R[X]/(X ^ N)` for `N ≤ n * M`. -/
noncomputable def jetExpand (n : ℕ) (hn : n ≠ 0) (h : N ≤ n * M) :
    AdjoinRoot (Polynomial.X ^ M : R[X]) →ₐ[R] AdjoinRoot (Polynomial.X ^ N : R[X]) :=
  AlgHom.liftOfSurjective (jet R M) jet_surjective ((jet R N).comp (expand n hn)) (by
    simp only [AlgHom.toRingHom_eq_coe, ker_jet, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply]
    rw [map_pow, expand_X, ← pow_mul]
    exact jet_X_pow_eq_zero_of_le h)

variable (n : ℕ) (hn : n ≠ 0) (h : N ≤ n * M)

/-- Taking the target jet after expansion only requires the source jet. -/
@[simp] theorem jetExpand_jet (f : R⟦X⟧) :
    jetExpand n hn h (jet R M f) = jet R N (expand n hn f) := by
  rw [jetExpand, AlgHom.liftOfSurjective_apply, AlgHom.comp_apply]

/-- Expanding a polynomial class gives the class of the expanded polynomial. -/
@[simp] theorem jetExpand_mk (p : R[X]) :
    jetExpand n hn h (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (Polynomial.expand R n p) := by
  rw [← jet_coe, jetExpand_jet, expand_coe, jet_coe]

@[simp] theorem jetExpand_root :
    jetExpand n hn h (AdjoinRoot.root (Polynomial.X ^ M : R[X])) = AdjoinRoot.root _ ^ n := by
  rw [← jet_X, jetExpand_jet, expand_X, map_pow, jet_X]

@[simp] theorem jetExpand_of (r : R) :
    jetExpand n hn h (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := by
  rw [← jet_C, jetExpand_jet, expand_C, jet_C]

/-- Expansion preserves the constant coefficient at positive jet lengths. -/
@[simp] theorem jetConstantCoeff_jetExpand (h : N + 1 ≤ n * (M + 1))
    (x : AdjoinRoot (Polynomial.X ^ (M + 1) : R[X])) :
    jetConstantCoeff R N (jetExpand n hn h x) = jetConstantCoeff R M x := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetExpand_jet, jetConstantCoeff_jet, constantCoeff_expand, jetConstantCoeff_jet]

/-- Substitution with exponent one is reduction to the target length. -/
@[simp] theorem jetExpand_one (k : N ≤ 1 * M) :
    jetExpand (R := R) 1 one_ne_zero k =
      AdjoinRoot.algHomOfDvd R (Polynomial.X ^ M : R[X]) (Polynomial.X ^ N)
        (pow_dvd_pow Polynomial.X (by simpa using k)) := by
  apply AlgHom.ext
  intro x
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetExpand_jet, expand_one_apply, algHomOfDvd_jet (N := N) (M := M) (by simpa using k)]

/-- Expansion commutes with simultaneous truncation of source and target. -/
theorem algHomOfDvd_jetExpand {M' N' : ℕ} (hM : M' ≤ M) (hN : N' ≤ N) (h' : N' ≤ n * M')
    (x : AdjoinRoot (Polynomial.X ^ M : R[X])) :
    AdjoinRoot.algHomOfDvd R (Polynomial.X ^ N : R[X]) (Polynomial.X ^ N')
        (pow_dvd_pow Polynomial.X hN) (jetExpand n hn h x) =
      jetExpand n hn h' (AdjoinRoot.algHomOfDvd R (Polynomial.X ^ M : R[X])
        (Polynomial.X ^ M') (pow_dvd_pow Polynomial.X hM) x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetExpand_jet, algHomOfDvd_jet hN, algHomOfDvd_jet hM, jetExpand_jet]

/-- Expansion commutes with coefficient homomorphisms. -/
@[simp] theorem jetMap_jetExpand (φ : R →+* S) (x : AdjoinRoot (Polynomial.X ^ M : R[X])) :
    jetMap φ N (jetExpand n hn h x) = jetExpand n hn h (jetMap φ M x) := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetExpand_jet, map_jet, map_jet, jetExpand_jet, map_expand]

/-- Successive power substitutions multiply their exponents. -/
theorem jetExpand_jetExpand (m : ℕ) (hm : m ≠ 0) (k : M ≤ m * L)
    (x : AdjoinRoot (Polynomial.X ^ L : R[X])) :
    jetExpand n hn h (jetExpand m hm k x) =
      jetExpand (n * m) (mul_ne_zero hn hm)
        (by rw [mul_assoc]; exact h.trans (Nat.mul_le_mul_left n k)) x := by
  obtain ⟨f, rfl⟩ := jet_surjective x
  rw [jetExpand_jet, jetExpand_jet, jetExpand_jet, expand_mul]

end PowerSeries
