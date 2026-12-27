/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.FiniteEtaleSplitRoot
public import TauCeti.RingTheory.Huber.Basic
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra

/-!
# A pseudouniformizer whose p-th power divides p

In a complete Hausdorff Tate ring without nonsplit finite étale covers, suppose that the prime
`p` is topologically nilpotent. Following Scholze, *Étale cohomology of diamonds*, §15,
proof of Lemma 15.3, we solve `X^(p^n) = ϖ₀ (1 + X)` for a pseudouniformizer `ϖ₀`.
The strict inequality `n < p^(n-1)` ensures that the quotient by the p-th power of the
new pseudouniformizer is topologically nilpotent, as in Berkeley Lecture 10, Lemma 10.1.6.
-/

open Polynomial

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]

/-- Every solution of the equation is a pseudouniformizer. The factor `1 + x` is a unit
of the power-bounded subring and the quotient of `p` by `x^p` is topologically nilpotent. -/
theorem isPseudoUniformizer_of_pow_eq_mul_one_add {p n : ℕ} (hp : p.Prime)
    (hn0 : n ≠ 0) (hn : n < p ^ (n - 1)) {w x : powerBoundedSubring R}
    (hw : IsPseudoUniformizer (w : R)) (hdiv : w ∣ (p : powerBoundedSubring R) ^ n)
    (hx : x ^ (p ^ n) = w * (1 + x)) :
    IsPseudoUniformizer (x : R) ∧ IsUnit (1 + x) ∧
      ∃ y : powerBoundedSubring R, (p : powerBoundedSubring R) = x ^ p * y ∧
        IsTopologicallyNilpotent (y : R) := by
  have hd : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have ht : IsTopologicallyNilpotent (x : R) := by
    apply (isTopologicallyNilpotent_pow_iff hd).mp
    rw [← Subring.coe_pow, hx, Subring.coe_mul, mul_comm]
    exact (mem_powerBoundedSubring.mp (1 + x).property).isTopologicallyNilpotent_mul
      hw.isTopologicallyNilpotent
  have hu := isUnit_one_add_powerBoundedSubring ht
  have hunit : IsUnit (x : R) := by
    apply (isUnit_pow_iff hd).mp
    rw [← Subring.coe_pow, hx, Subring.coe_mul]
    exact hw.isUnit.mul (hu.map (powerBoundedSubring R).subtype)
  refine ⟨isPseudoUniformizer_iff.mpr ⟨hunit, ht⟩, hu, ?_⟩
  obtain ⟨b, hb⟩ := hu.dvd (a := (1 : powerBoundedSubring R))
  obtain ⟨a, ha⟩ := hdiv
  have hpn : p * n < p ^ n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hn hp.pos
  obtain ⟨u, hu'⟩ := hunit
  let y := (↑(u⁻¹) : R) ^ p * p
  have he : y ^ n = (a * b : powerBoundedSubring R).val * (u : R) ^ (p ^ n - p * n) := by
    apply (u.isUnit.pow (p * n)).mul_left_cancel
    calc
      _ = (p : R) ^ n := by
        -- The inner equality cancels the inverse before taking the n-th power.
        rw [pow_mul, ← mul_pow, show (u : R) ^ p * y = (p : R) by
          dsimp [y]
          rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]]
      _ = (x ^ (p ^ n) * (a * b) : powerBoundedSubring R).val := by
        rw [hx, mul_assoc, mul_comm a b, ← mul_assoc (1 + x), ← hb]
        rw [one_mul, ← ha]
        simp
      _ = _ := by
        rw [Subring.coe_mul, Subring.coe_pow, ← hu', mul_left_comm, ← pow_add,
          Nat.add_sub_of_le hpn.le]
        exact mul_comm _ _
  have hy : IsTopologicallyNilpotent y := by
    apply (isTopologicallyNilpotent_pow_iff hn0).mp
    rw [he]
    exact (mem_powerBoundedSubring.mp (a * b).property).isTopologicallyNilpotent_mul
      (by rw [hu']; exact ht.pow (Nat.sub_ne_zero_of_lt hpn))
  refine ⟨⟨y, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent hy)⟩, ?_, hy⟩
  apply Subtype.ext
  -- Expose the coercions of the quotient and the natural number in the ambient ring.
  change (p : R) = (x : R) ^ p * y
  dsimp [y]
  rw [← hu', ← mul_assoc, ← mul_pow, Units.mul_inv]
  simp

/-- For a given pseudouniformizer, the equation in P1.32 has a power-bounded solution
when the prime power is divisible by that pseudouniformizer in the power-bounded subring. -/
theorem exists_pow_eq_mul_one_add [IsFiniteEtaleSplit R] {p n : ℕ}
    (hn : 1 < p ^ n) {w : powerBoundedSubring R} (hw : IsPseudoUniformizer (w : R))
    (hdiv : w ∣ (p : powerBoundedSubring R) ^ n) :
    ∃ x : powerBoundedSubring R, x ^ (p ^ n) = w * (1 + x) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  let d := p ^ n
  let P := X ^ d - C w * (1 + X)
  have hdeg : (C w * (1 + X)).natDegree < d :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (by simpa [d] using hn))
  have hm : P.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg))
  have hd : 0 < P.natDegree := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
    exact Nat.zero_lt_of_lt hn
  let Q := P.map (powerBoundedSubring R).subtype
  let B := AdjoinRoot Q
  let : TopologicalSpace B := moduleTopology R B
  have : IsModuleTopology R B := ⟨rfl⟩
  have : Module.Finite R B := (hm.map _).finite_adjoinRoot
  let x := AdjoinRoot.root Q
  let f := AdjoinRoot.of Q
  have hx : IsPowerBounded x := isPowerBounded_adjoinRoot_root hm
  obtain ⟨a, ha⟩ := hdiv
  obtain ⟨u, hu⟩ := hw.isUnit
  have he : x ^ d = f w * (1 + x) := by
    have h := AdjoinRoot.eval₂_root Q
    simpa [Q, P, x, f, sub_eq_zero] using h
  have : NonarchimedeanRing B := nonarchimedeanRing_of_isModuleTopology R B
  have hxnil : IsTopologicallyNilpotent x := by
    apply (isTopologicallyNilpotent_pow_iff (Nat.zero_lt_of_lt hn).ne').mp
    rw [he, mul_comm]
    have hmap : IsTopologicallyNilpotent (f w) := by
      -- Identify the local name for the quotient map with the algebra structure.
      rw [show f = algebraMap R B from (AdjoinRoot.algebraMap_eq Q).symm]
      exact IsTopologicallyNilpotent.map (continuous_algebraMap R B) hw.isTopologicallyNilpotent
    exact (isPowerBounded_one.add hx).isTopologicallyNilpotent_mul hmap
  have ht : IsTopologicallyNilpotent (f a * x ^ (d - 1)) := by
    have ha' : IsPowerBounded (f a) := by
      rw [show f = algebraMap R B from (AdjoinRoot.algebraMap_eq Q).symm]
      exact IsPowerBounded.algebraMap_of_isModuleTopology (mem_powerBoundedSubring.mp a.property)
    exact ha'.isTopologicallyNilpotent_mul (hxnil.pow (Nat.sub_ne_zero_of_lt hn))
  have hder : AdjoinRoot.mk Q (derivative Q) =
      algebraMap R B ↑(-u) * (1 - f a * x ^ (d - 1)) := by
    have hcast : (d : R) = (u : R) * a := by
      rw [hu, ← Subring.coe_mul, ← ha]
      simp [d]
    -- Use the quotient map to evaluate the derivative at the class of X.
    rw [show algebraMap R B = f from AdjoinRoot.algebraMap_eq Q]
    simp [Q, P, derivative_pow, f, x, hcast, hu]
    ring
  obtain ⟨r, hr⟩ := exists_isRoot_powerBoundedSubring_of_mk_derivative_eq hm hd (-u) ht hder
  exact ⟨r, by simpa [IsRoot.def, P, d, sub_eq_zero] using hr⟩

/-- A complete Hausdorff Tate ring with no nonsplit finite étale covers admits a
pseudouniformizer whose p-th power divides the topologically nilpotent prime `p` in
the power-bounded subring, with topologically nilpotent quotient. -/
theorem exists_isPseudoUniformizer_pow_dvd_p [IsFiniteEtaleSplit R] {p : ℕ} (hp : p.Prime)
    (ht : IsTopologicallyNilpotent (p : R)) :
    ∃ x y : powerBoundedSubring R, IsPseudoUniformizer (x : R) ∧
      (p : powerBoundedSubring R) = x ^ p * y ∧ IsTopologicallyNilpotent (y : R) := by
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  let w : powerBoundedSubring R :=
    ⟨u, mem_powerBoundedSubring.mpr (.of_isTopologicallyNilpotent hu.isTopologicallyNilpotent)⟩
  obtain ⟨v, hv⟩ := hu.isUnit
  have hmem : ∀ᶠ n in Filter.atTop, (↑(v⁻¹) : R) * (p : R) ^ n ∈ powerBoundedSubring R :=
    ((tendsto_const_nhds (x := (↑(v⁻¹) : R))).mul ht).eventually
      ((isOpen_powerBoundedSubring R).mem_nhds (by simp))
  obtain ⟨n, hm, hn⟩ := (hmem.and (Filter.eventually_ge_atTop 4)).exists
  have hdiv : w ∣ (p : powerBoundedSubring R) ^ n := by
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    -- Compute the witness using the inverse of the ambient unit.
    change ↑((p : powerBoundedSubring R) ^ n) = u * ((↑(v⁻¹) : R) * (p : R) ^ n)
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
    simp
  have hlt : n < p ^ (n - 1) := by
    have h : n - 2 < 2 ^ (n - 2) := Nat.lt_two_pow_self
    -- Express the exponent as a successor to use the lower bound for the previous power.
    rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
    have h' := Nat.pow_le_pow_left hp.two_le (n - 2)
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul h' hp.two_le)
  have hd : 1 < p ^ n := one_lt_pow₀ hp.one_lt (by omega)
  obtain ⟨x, hx⟩ := exists_pow_eq_mul_one_add hd hu hdiv
  obtain ⟨hxu, _, y, hy⟩ := isPseudoUniformizer_of_pow_eq_mul_one_add hp (by omega) hlt hu hdiv hx
  exact ⟨x, y, hxu, hy⟩

end TauCeti.Huber

