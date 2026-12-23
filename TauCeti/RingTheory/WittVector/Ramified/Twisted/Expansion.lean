/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Teichmuller
public import TauCeti.RingTheory.WittVector.Ramified.Verschiebung
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import TauCeti.RingTheory.Polynomial.AdicEvaluation

/-!
# Expansions in twisted Teichmüller representatives

For a polynomial `Q` reducing to `X ^ q`, every ramified Witt vector admits a unique expansion
`∑ V^i [aᵢ]_Q`. We express convergence by equality at every finite truncation. This works for
arbitrary coefficient algebras and uses only that the representatives split coordinate zero.

Over a perfect residue algebra, the same vectors admit unique expansions `∑ π^i [bᵢ]_Q`.
Their digits are related by `aᵢ = bᵢ ^ (q ^ i)`. Moreover, iterating `Q` on arbitrary lifts of
the inverse Frobenius iterates of `a` recovers `[a]_Q` in the `π`-adic topology, with an explicit
error bound. Neither argument requires multiplicativity of the representatives.

Reference: Fargues and Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
§1.2.1, Proposition 1.2.7.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Finset Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
  {π : O} [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "W" => RamifiedWittVector π
local notation "q" => Nat.card (ResidueField O)

variable (Q : Polynomial O)
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = Polynomial.X ^ Nat.card (ResidueField O))]

/-- The unique `V`-adic expansion in `Q`-Teichmüller representatives over any `O`-algebra. -/
theorem existsUnique_verschiebung_twistedTeichmuller (x : W A) :
    ∃! a : ℕ → A, ∀ n, truncate n x =
      truncate n (∑ i ∈ range n, (verschiebung ^ i) (twistedTeichmuller Q (a i))) :=
  existsUnique_verschiebung_expansion _ (fun _ ↦ coeff_zero_twistedTeichmuller _) x

/-- On a residue algebra, evaluating `Q` on a representative lifts the `q`-power map. -/
theorem iterate_aeval_twistedTeichmuller (hπ : algebraMap O A π = 0) (n : ℕ) (a : A) :
    (fun z ↦ Polynomial.aeval z Q)^[n] (twistedTeichmuller Q a : W A) =
      twistedTeichmuller Q (a ^ q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Polynomial.aeval (a ^ q ^ n) Q = (a ^ q ^ n) ^ q := by
      have hd : algebraMap O A π ∣ Polynomial.aeval (a ^ q ^ n) Q - (a ^ q ^ n) ^ q :=
        Polynomial.dvd_aeval_sub_pow Fact.out _
      rwa [hπ, zero_dvd_iff, sub_eq_zero] at hd
    rw [Function.iterate_succ_apply', ih, aeval_twistedTeichmuller, h, pow_succ, pow_mul]

/-- On residue algebras a uniformizer digit is a Verschiebung digit with its coefficient
raised to the corresponding power of Frobenius. -/
theorem pow_mul_twistedTeichmuller (hπ : algebraMap O A π = 0) (i : ℕ) (a : A) :
    algebraMap O (W A) π ^ i * twistedTeichmuller Q a =
      (verschiebung ^ i) (twistedTeichmuller Q (a ^ q ^ i)) := by
  have hc : Function.Commute (frobenius (π := π) (A := A)) (fun z ↦ Polynomial.aeval z Q) :=
    fun z ↦ (Polynomial.aeval_algHom_apply frobenius z Q).symm
  rw [← verschiebung_pow_frobenius_pow hπ, AlgHom.coe_pow,
    hc.iterate_eq_of_map_eq i (by simp), iterate_aeval_twistedTeichmuller Q hπ]

/-- Over a perfect residue algebra the `Q`-Teichmüller representatives give unique
uniformizer expansions, with the first `n` terms correct modulo `π ^ n`. -/
theorem existsUnique_pow_mul_twistedTeichmuller [PerfectRing A q] (hπ : algebraMap O A π = 0)
    (x : W A) :
    ∃! b : ℕ → A, ∀ n, algebraMap O (W A) π ^ n ∣
      x - ∑ i ∈ range n, algebraMap O (W A) π ^ i * twistedTeichmuller Q (b i) := by
  have hbij : Function.Bijective (fun b : ℕ → A ↦ fun i ↦ b i ^ q ^ i) :=
    (Equiv.piCongrRight fun i : ℕ ↦ Equiv.ofBijective (fun a : A ↦ a ^ q ^ i)
      PerfectRing.bijective_frobenius).bijective
  simp_rw [pow_dvd_iff_truncate_eq_zero hπ PerfectRing.bijective_frobenius.surjective,
    map_sub, sub_eq_zero, pow_mul_twistedTeichmuller Q hπ]
  exact hbij.existsUnique_iff.mp (existsUnique_verschiebung_twistedTeichmuller Q x)

/-- If the zeroth coordinate of `y` is a `q ^ n`-th root of `a`, iterating `Q` on `y` gives
the representative of `a` modulo `π ^ (n + 1)`. -/
theorem pow_succ_dvd_iterate_aeval_sub_twistedTeichmuller (hπ : algebraMap O A π = 0)
    (hq : Function.Surjective fun b : A ↦ b ^ q) (n : ℕ) (y : W A) {a : A}
    (hy : y.coeff 0 ^ q ^ n = a) :
    algebraMap O (W A) π ^ (n + 1) ∣
      (fun z ↦ Polynomial.aeval z Q)^[n] y - twistedTeichmuller Q a := by
  have hd : algebraMap O (W A) π ∣ y - twistedTeichmuller Q (y.coeff 0) := by
    rw [← pow_one (algebraMap O (W A) π), pow_dvd_iff_truncate_eq_zero hπ hq,
      map_sub, sub_eq_zero]
    ext i
    simp [Subsingleton.elim i 0]
  rw [← hy, ← iterate_aeval_twistedTeichmuller Q hπ]
  exact Polynomial.pow_succ_dvd_iterate_aeval_sub
    (algebraMap_dvd_natCard_residueField (Fact.out : maximalIdeal O = Ideal.span {π}).le)
    Fact.out hd n

/-- The `π`-adic limit formula for the `Q`-Teichmüller representative. At each stage one may
choose any lift of any `q ^ n`-th root. In particular for perfect residue algebras these are
arbitrary lifts of the inverse Frobenius iterates. -/
theorem tendsto_iterate_aeval_twistedTeichmuller [TopologicalSpace (W A)]
    (hI : IsAdic (Ideal.span {algebraMap O (W A) π})) (hπ : algebraMap O A π = 0)
    (hq : Function.Surjective fun b : A ↦ b ^ q) (a : A) (y : ℕ → W A)
    (hy : ∀ n, (y n).coeff 0 ^ q ^ n = a) :
    Tendsto (fun n ↦ (fun z ↦ Polynomial.aeval z Q)^[n] (y n)) atTop
      (𝓝 (twistedTeichmuller Q a)) := by
  refine (hI.hasBasis_nhds _).tendsto_right_iff.mpr fun k _ ↦ ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  refine ⟨_ - twistedTeichmuller Q a, ?_, add_sub_cancel _ _⟩
  rw [Ideal.span_singleton_pow]
  apply Ideal.mem_span_singleton.mpr
  exact (pow_dvd_pow _ (Nat.le_succ_of_le hn)).trans
    (pow_succ_dvd_iterate_aeval_sub_twistedTeichmuller Q hπ hq n (y n) (hy n))

end TauCeti.RamifiedWittVector
