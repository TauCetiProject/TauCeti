/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Depth
public import TauCeti.Topology.Algebra.Group.PValuation
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Order.Filter.Pi
import TauCeti.RingTheory.Multiplicity

/-!
# The `p`-valuation of the pro-`p` Iwahori subgroup

Let `R` be a commutative ring which is complete and separated for the `p`-adic topology and in
which `p` is not a zero divisor, and let `U` be the group of matrices in `GL_m(R)` which are upper
unitriangular modulo `p`. Write `v_p(x)` for the multiplicity `emultiplicity p x` of `p` in an
element `x` of `R`, which is infinite for `x = 0`. If `p > m + 1`, then

`ω(g) = min_{i, j} (v_p((g - 1)_{i j}) + (j - i) / m)`

is a saturated `p`-valuation on `U`, which defines its topology. It restricts to a saturated
`p`-valuation on the matrices of determinant one in `U`. For `m = 2` its value is

`ω((1 + pa, b; pc, 1 + pd)) = min (1 + v_p(a), 1/2 + v_p(b), 1/2 + v_p(c), 1 + v_p(d))`.

If `R` is the ring of integers of a finite unramified extension of `ℚ_p`, then `p` generates its
maximal ideal, `v_p` is the normalized valuation, and `U` is the pro-`p` Iwahori subgroup
`TauCeti.iwahoriOne (Fin m) R` of `GL_m(R)`.

If `m ≥ 2` and `R` is nontrivial, `ω` takes values which are not integers, unlike the canonical
valuation of a uniform group: a unipotent matrix with a single entry `1` just above the diagonal has
the value `1 / m`. The bound `p > m + 1` cannot be relaxed: for `m = 2` and `p = 3` the value `1/2`
is not greater than `1 / (p - 1)`.

## Main definitions

* `TauCeti.iwahoriPValuation`: the `p`-valuation on the matrices in `GL_m(R)` which are upper
  unitriangular modulo `p`.
* `TauCeti.iwahoriPValuationSL`: its restriction to `SL_m(R)`.

## Main results

* `TauCeti.isSaturated_iwahoriPValuation`, `TauCeti.isSaturated_iwahoriPValuationSL`: both are
  saturated.
* `TauCeti.natCast_div_le_iwahoriPValuation_iff`, `TauCeti.natCast_div_le_iwahoriPValuationSL_iff`:
  the filtration of `ω` at the weights `k / m` is the Iwahori filtration.
* `TauCeti.iwahoriPValuation_conj`, `TauCeti.iwahoriPValuationSL_conj`: `ω` is invariant under
  conjugation by the matrices in `GL_m(R)` which are upper triangular modulo `p`, in particular by
  the diagonal torus.
* `TauCeti.iwahoriPValuation_fin_two_apply`, `TauCeti.iwahoriPValuationSL_fin_two_apply`: the
  formula for `2 × 2` matrices.

## References

* M. Lazard, *Groupes analytiques p-adiques*, III.3.2.7.
* P. Schneider, *p-Adic Lie Groups*, §23.
* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL₂*, §5.3.
-/

public section

open Filter Ideal Matrix Topology
open scoped ENNReal commutatorElement

namespace TauCeti

variable {R : Type*} [CommRing R] {I : Ideal R} {p m : ℕ}

private theorem mem_iwahoriFiltration_zero {g : GL (Fin m) R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) I) : g ∈ iwahoriFiltration m I 0 := by
  rw [← iwahoriFiltration_one] at hg
  exact antitone_iwahoriFiltration zero_le_one hg

/-! ### The depth of a `p`-th power -/

section Pow

variable {g : GL (Fin m) R}

/-- If `n` has level `k ≥ 1` and `p > m + 1`, then `(1 + n) ^ p = 1 + p n` up to level
`k + m + 1`. -/
private theorem one_add_pow_sub_mem [Fact p.Prime] (hpI : (p : R) ∈ I) (hmp : m + 1 < p) {k : ℕ}
    (hk : k ≠ 0) {n : Matrix (Fin m) (Fin m) R} (hn : n ∈ iwahoriRadicalPow m I k) :
    (1 + n) ^ p - 1 - (p : R) • n ∈ iwahoriRadicalPow m I (k + m + 1) := by
  have hp : p.Prime := Fact.out
  have hpow (i : ℕ) : n ^ i ∈ iwahoriRadicalPow m I (i * k) := by
    induction i with
    | zero => simpa using one_mem_iwahoriRadicalPow (n := m) (J := I)
    | succ i ih => simpa [pow_succ, add_mul] using mul_mem_iwahoriRadicalPow ih hn
  have hsum : (1 + n) ^ p - 1 - (p : R) • n =
      ∑ i ∈ Finset.Ico 2 p, (p.choose i : R) • n ^ i + n ^ p := by
    have hterm {i : ℕ} (hi : 2 ≤ i) :
        n ^ 2 * ((p.choose i : Matrix (Fin m) (Fin m) R) * n ^ (i - 2)) =
          (p.choose i : R) • n ^ i := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [one_add_pow_eq_one_add_mul_add_sq_mul, Finset.mul_sum, Finset.sum_Ico_succ_top hp.two_le,
      Finset.sum_congr rfl fun i hi ↦ hterm (Finset.mem_Ico.mp hi).1, hterm hp.two_le,
      Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    abel
  rw [hsum]
  refine add_mem (sum_mem fun i hi ↦ ?_) ?_
  · -- the binomial coefficient is divisible by `p`, and `n ^ i` has level at least `2 k`
    obtain ⟨hi2, hip⟩ := Finset.mem_Ico.mp hi
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (by omega) hip
    have hle : k + 1 ≤ i * k := by nlinarith [Nat.pos_of_ne_zero hk]
    have := smul_mem_iwahoriRadicalPow_add hpI
      (nsmul_mem (antitone_iwahoriRadicalPow hle (hpow i)) c)
    rw [show k + 1 + m = k + m + 1 by ring] at this
    convert this using 1
    rw [hc, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul R c]
  · have hle : k + m + 1 ≤ p * k := by nlinarith [Nat.pos_of_ne_zero hk]
    exact antitone_iwahoriRadicalPow hle (hpow p)

private theorem pow_mem_iwahoriFiltration_add_iff [Fact p.Prime] (hp0 : (p : R) ∈ nonZeroDivisors R)
    (hmp : m + 1 < p) (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))
    {k : ℕ} :
    g ^ p ∈ iwahoriFiltration m (span {(p : R)}) (k + m) ↔
      g ∈ iwahoriFiltration m (span {(p : R)}) k := by
  have key {l : ℕ} (hl : l ≠ 0) (hgl : g ∈ iwahoriFiltration m (span {(p : R)}) l) :
      (g ^ p).val - 1 - (p : R) • (g.val - 1) ∈
        iwahoriRadicalPow m (span {(p : R)}) (l + m + 1) := by
    simpa using one_add_pow_sub_mem (mem_span_singleton_self _) hmp hl
      (mem_iwahoriFiltration_iff_sub_one_mem.mp hgl)
  constructor
  · intro H
    -- climb the filtration one step at a time
    suffices ∀ l, l ≤ k → g ∈ iwahoriFiltration m (span {(p : R)}) l from this k le_rfl
    intro l
    induction l with
    | zero => exact fun _ ↦ mem_iwahoriFiltration_zero hg
    | succ l ih =>
      intro hlk
      rcases eq_or_ne l 0 with rfl | hl
      · simpa only [zero_add, iwahoriFiltration_one] using hg
      rw [mem_iwahoriFiltration_iff_sub_one_mem, ← smul_mem_iwahoriRadicalPow_add_iff hp0]
      have H' := mem_iwahoriFiltration_iff_sub_one_mem.mp
        (antitone_iwahoriFiltration (by omega : l + m + 1 ≤ k + m) H)
      have := sub_mem H' (key hl (ih (by omega)))
      rwa [sub_sub_cancel, show l + m + 1 = l + 1 + m by ring] at this
  · have hpow {l : ℕ} (hl : l ≠ 0) (H : g ∈ iwahoriFiltration m (span {(p : R)}) l) :
        g ^ p ∈ iwahoriFiltration m (span {(p : R)}) (l + m) := by
      have := add_mem (antitone_iwahoriRadicalPow (Nat.le_succ _) (key hl H))
        (smul_mem_iwahoriRadicalPow_add (mem_span_singleton_self _)
          (mem_iwahoriFiltration_iff_sub_one_mem.mp H))
      rwa [sub_add_cancel, ← mem_iwahoriFiltration_iff_sub_one_mem] at this
    rcases eq_or_ne k 0 with rfl | hk
    · exact fun _ ↦ antitone_iwahoriFiltration (by omega)
        (hpow one_ne_zero (iwahoriFiltration_one.ge hg))
    · exact hpow hk

private theorem iwahoriDepth_pow_sub_one [Fact p.Prime] (hp0 : (p : R) ∈ nonZeroDivisors R)
    (hmp : m + 1 < p) (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})) :
    iwahoriDepth (span {(p : R)}) ((g ^ p).val - 1) =
      iwahoriDepth (span {(p : R)}) (g.val - 1) + m := by
  have hg0 := upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup hg
  have hpow (k : ℕ) :
      ((k + m : ℕ) : ℕ∞) ≤ iwahoriDepth (span {(p : R)}) ((g ^ p).val - 1) ↔
        ((k + m : ℕ) : ℕ∞) ≤ iwahoriDepth (span {(p : R)}) (g.val - 1) + m := by
    rw [natCast_le_iwahoriDepth_sub_one_iff (pow_mem hg0 p),
      pow_mem_iwahoriFiltration_add_iff hp0 hmp hg, ← natCast_le_iwahoriDepth_sub_one_iff hg0,
      Nat.cast_add, ENat.add_le_add_iff_right (ENat.natCast_ne_top m)]
  refine ENat.eq_of_forall_natCast_le_iff fun a ↦ ?_
  rcases le_total a m with ha | ha
  · -- both sides are at least `m`
    have h : ((0 + m : ℕ) : ℕ∞) ≤ iwahoriDepth (span {(p : R)}) (g.val - 1) + m := by simp
    have ha : (a : ℕ∞) ≤ (0 + m : ℕ) := Nat.cast_le.mpr (by omega)
    exact iff_of_true (ha.trans ((hpow 0).mpr h)) (ha.trans h)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
    exact hpow k

end Pow

/-! ### Division of the depth by `m` -/

section Div

variable (A : Matrix (Fin m) (Fin m) R)

/-- For `m = 0` the depth of every matrix is infinite, so the division by `m` is harmless. -/
private theorem iwahoriDepth_eq_top_of_eq_zero (hm : m = 0) : iwahoriDepth I A = ⊤ := by
  subst hm
  rw [Subsingleton.elim A 0, iwahoriDepth_zero]

private theorem natCast_div_le_iwahoriDepth_div_iff {k : ℕ} :
    (k : ℝ≥0∞) / m ≤ (iwahoriDepth I A : ℝ≥0∞) / m ↔ (k : ℕ∞) ≤ iwahoriDepth I A := by
  rcases eq_or_ne m 0 with hm | hm
  · rw [iwahoriDepth_eq_top_of_eq_zero A hm, ENat.toENNReal_top,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
    simp
  · have hm' : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm
    rw [ENNReal.div_le_iff hm' (ENNReal.natCast_ne_top m),
      ENNReal.div_mul_cancel hm' (ENNReal.natCast_ne_top m), ← ENat.toENNReal_coe,
      ENat.toENNReal_le]

private theorem iwahoriDepth_div_eq_top_iff :
    (iwahoriDepth I A : ℝ≥0∞) / m = ⊤ ↔ iwahoriDepth I A = ⊤ := by
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriDepth_eq_top_of_eq_zero A hm,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · simp [ENNReal.div_eq_top_iff, hm]

private theorem iwahoriDepth_add_div :
    ((iwahoriDepth I A + m : ℕ∞) : ℝ≥0∞) / m = (iwahoriDepth I A : ℝ≥0∞) / m + 1 := by
  rw [ENat.toENNReal_add, ENat.toENNReal_coe]
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriDepth_eq_top_of_eq_zero A hm,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · rw [ENNReal.add_div, ENNReal.div_self (by exact_mod_cast hm) (ENNReal.natCast_ne_top m)]

variable {A}

/-- A matrix whose depth divided by `m` is at least `k` lies in the `k`-th level. -/
private theorem mem_of_natCast_le_iwahoriDepth_div {k : ℕ} (hk : k ≠ 0)
    (h : (k : ℝ≥0∞) ≤ (iwahoriDepth I A : ℝ≥0∞) / m) : A ∈ iwahoriRadicalPow m I k := by
  rw [← natCast_le_iwahoriDepth_iff hk]
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriDepth_eq_top_of_eq_zero A hm]
  · rw [← ENat.toENNReal_le, ENat.toENNReal_coe]
    refine h.trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_))
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm

/-- A matrix of level `m k` has depth at least `k` after division by `m`. -/
private theorem natCast_le_iwahoriDepth_div_of_mem {k : ℕ}
    (h : A ∈ iwahoriRadicalPow m I (m * k)) :
    (k : ℝ≥0∞) ≤ (iwahoriDepth I A : ℝ≥0∞) / m := by
  have hle : ((m * k : ℕ) : ℕ∞) ≤ iwahoriDepth I A := by
    rcases eq_or_ne (m * k) 0 with h0 | h0
    · simp [h0]
    · exact (natCast_le_iwahoriDepth_iff h0).mpr h
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriDepth_eq_top_of_eq_zero A hm,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · refine le_trans (le_of_eq ?_) ((natCast_div_le_iwahoriDepth_div_iff A).mpr hle)
    rw [Nat.cast_mul, ENNReal.mul_div_right_comm,
      ENNReal.div_self (by exact_mod_cast hm) (ENNReal.natCast_ne_top m), one_mul]

end Div

/-! ### Approximate roots -/

section Roots

/-- Two elements of the double centralizer of a single element commute. -/
private theorem commute_of_mem_centralizer_centralizer {G : Type*} [Group G] {x a b : G}
    (ha : a ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set G))
    (hb : b ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set G)) : Commute a b :=
  Set.centralizer_centralizer_comm_of_comm (Set.pairwise_singleton _ _) a ha b hb

/-- If `z = 1 + ϖ n` centralizes `C` and `ϖ` is not a zero divisor, then `u = 1 + n` centralizes
`C`. -/
private theorem mem_centralizer_of_smul_eq {ϖ : R} (hϖ : ϖ ∈ nonZeroDivisors R)
    {C : Subgroup (upperUnitriangularCongruenceSubgroup (Fin m) I)}
    {z u : upperUnitriangularCongruenceSubgroup (Fin m) I}
    (hz : z ∈ Subgroup.centralizer (C : Set _)) {n : Matrix (Fin m) (Fin m) R}
    (hpn : ϖ • n = z.val.val - 1) (hu : u.val.val = 1 + n) :
    u ∈ Subgroup.centralizer (C : Set _) := by
  refine Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_
  have hcz := congrArg (fun a : upperUnitriangularCongruenceSubgroup (Fin m) I ↦ a.val.val)
    (Subgroup.mem_centralizer_iff.mp hz c hc)
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, hu] at hcz ⊢
  rw [← sub_add_cancel z.val.val 1, ← hpn, mul_add, add_mul, mul_one, one_mul, add_left_inj,
    mul_smul_comm, smul_mul_assoc] at hcz
  have hcn : c.val.val * n = n * c.val.val :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hϖ).left.matrix hcz
  rw [mul_add, add_mul, mul_one, one_mul, hcn]

/-- An element `x` of level greater than `m` is approximated to any level by the `p`-th powers of
elements which commute with everything that commutes with `x`. -/
private theorem exists_mem_centralizer_mul_inv_pow_mem [Fact p.Prime]
    (hJ : span {(p : R)} ≤ Ring.jacobson R) (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)
    {x : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})}
    (hx : x.val ∈ iwahoriFiltration m (span {(p : R)}) (1 + m)) (k : ℕ) :
    ∃ y ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _),
      (x * (y ^ p)⁻¹).val ∈ iwahoriFiltration m (span {(p : R)}) (k + 1 + m) := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simpa only [one_pow, inv_one, mul_one, zero_add] using hx⟩
  | succ k ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    set z := x * (y ^ p)⁻¹ with hz
    -- Write `z = 1 + p n`; then `y (1 + n)` is a better approximation.
    obtain ⟨n, hn, hpn⟩ := exists_smul_eq_of_mem_iwahoriRadicalPow_add
      (mem_iwahoriFiltration_iff_sub_one_mem.mp hxy)
    obtain ⟨u, hu, hun⟩ := exists_mem_iwahoriFiltration_coe_eq_one_add hJ k.succ_ne_zero hn
    let u' : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}) :=
      ⟨u, iwahoriFiltration_one.le (antitone_iwahoriFiltration (Nat.le_add_left 1 k) hu)⟩
    have hxC : x ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _) :=
      Subgroup.closure_le_centralizer_centralizer _ (Subgroup.subset_closure rfl)
    have hu'C : u' ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _) :=
      mem_centralizer_of_smul_eq hp0 (mul_mem hxC (inv_mem (pow_mem hy p))) hpn hun
    refine ⟨y * u', mul_mem hy hu'C, ?_⟩
    have hcomm : Commute y u' := commute_of_mem_centralizer_centralizer hy hu'C
    have hprod : x * ((y * u') ^ p)⁻¹ = z * (u' ^ p)⁻¹ := by
      rw [hcomm.mul_pow, hz, (hcomm.pow_pow p p).eq, _root_.mul_inv_rev, mul_assoc]
    rw [hprod, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_mem_iwahoriFiltration_iff (mem_iwahoriFiltration_zero (u' ^ p).property)]
    have happrox := neg_mem
      (one_add_pow_sub_mem (mem_span_singleton_self _) hmp k.succ_ne_zero hn)
    rw [show k + 1 + m + 1 = k + 1 + 1 + m by ring] at happrox
    convert happrox using 1
    rw [hpn, Subgroup.coe_pow, Units.val_pow_eq_pow_val, hun]
    abel

end Roots

/-! ### The topology and completeness -/

section Topology

variable [TopologicalSpace R]

/-- The powers of `𝔓` are a basis of neighbourhoods of `0` in the matrices. -/
private theorem hasBasis_nhds_zero_iwahoriRadicalPow (hadic : IsAdic I) :
    (𝓝 (0 : Matrix (Fin m) (Fin m) R)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ (iwahoriRadicalPow m I k : Set (Matrix (Fin m) (Fin m) R)) := by
  have hnhds : 𝓝 (0 : Matrix (Fin m) (Fin m) R) =
      Filter.pi fun _ : Fin m ↦ Filter.pi fun _ : Fin m ↦ 𝓝 (0 : R) := by
    refine nhds_pi.trans (congrArg Filter.pi (funext fun i ↦ ?_))
    exact nhds_pi
  rw [hnhds]
  refine (hadic.hasBasis_nhds_zero.pi_self_of_finite (ι := Fin m)).pi_self_of_finite
    (ι := Fin m) |>.to_hasBasis (fun n _ ↦ ⟨m * n, trivial, fun A hA i _ j _ ↦ ?_⟩)
      fun k _ ↦ ⟨k + 1, trivial, fun A hA ↦
        mem_iwahoriRadicalPow_of_forall_mem_pow fun i j ↦ hA i trivial j trivial⟩
  refine Ideal.pow_le_pow_right ?_ (mem_iwahoriRadicalPow_mul_iff.mp hA i j)
  split_ifs <;> omega

private theorem hasBasis_nhds_one_iwahoriFiltration (hadic : IsAdic I) :
    (𝓝 (1 : upperUnitriangularCongruenceSubgroup (Fin m) I)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ {g | g.val ∈ iwahoriFiltration m I k} := by
  have : IsTopologicalRing R := by
    rw [hadic]
    exact I.nonarchimedean.toIsTopologicalRing
  rw [nhds_subtype_eq_comap]
  refine ((GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk (Fin m)
    hadic.hasBasis_nhds_zero).comap _).to_hasBasis (fun n _ ↦ ⟨m * n, trivial, fun g hg ↦ ?_⟩)
      fun k _ ↦ ⟨k + 1, trivial, fun g hg ↦ ?_⟩
  · refine (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mpr fun i j ↦ ?_
    refine Ideal.pow_le_pow_right ?_ (mem_iwahoriFiltration_mul_iff.mp hg i j)
    split_ifs <;> omega
  · exact mem_iwahoriFiltration_iff_sub_one_mem.mpr (mem_iwahoriRadicalPow_of_forall_mem_pow
      fun i j ↦ (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hg i j)

private theorem completeSpace_upperUnitriangularCongruenceSubgroup [IsTopologicalRing R]
    (hadic : IsAdic I) [IsAdicComplete I R] :
    @CompleteSpace (upperUnitriangularCongruenceSubgroup (Fin m) I)
      (IsTopologicalGroup.rightUniformSpace _) := by
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace R := (hadic.isAdicComplete_iff.mp inferInstance).1
  let _ := IsTopologicalGroup.rightUniformSpace (upperUnitriangularCongruenceSubgroup (Fin m) I)
  let f : upperUnitriangularCongruenceSubgroup (Fin m) I → Matrix (Fin m) (Fin m) R :=
    fun g ↦ g.val.val
  -- `h g⁻¹ - 1` and `h - g` have the same level, so the inclusion into matrices is uniform.
  have hf : IsUniformInducing f := by
    refine ⟨?_⟩
    rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_one', comap_comap]
    refine ((hasBasis_nhds_zero_iwahoriRadicalPow hadic).comap _).eq_of_same_basis
      (((hasBasis_nhds_one_iwahoriFiltration hadic).comap _).congr (fun _ ↦ Iff.rfl) fun k _ ↦ ?_)
    ext q
    exact mul_inv_mem_iwahoriFiltration_iff (mem_iwahoriFiltration_zero q.1.property)
  -- Its image is the closed set `1 + 𝔓`.
  have hrange : Set.range f = (fun A ↦ A - 1) ⁻¹' (iwahoriRadicalPow m I 1 : Set _) := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact mem_iwahoriFiltration_iff_sub_one_mem.mp (iwahoriFiltration_one.ge g.property)
    · intro hA
      obtain ⟨g, hg, hgA⟩ := exists_mem_iwahoriFiltration_coe_eq_one_add
        (IsAdicComplete.le_jacobson _) one_ne_zero hA
      exact ⟨⟨g, iwahoriFiltration_one.le hg⟩, hgA.trans (add_sub_cancel 1 A)⟩
  refine hf.completeSpace (IsClosed.isComplete ?_)
  rw [hrange]
  exact IsClosed.preimage (continuous_id.sub continuous_const)
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
      ((hasBasis_nhds_zero_iwahoriRadicalPow hadic).mem_of_mem (i := 1) trivial)))

end Topology

/-! ### The valuation on the matrices in `GL_m` -/

variable [Fact p.Prime] [TopologicalSpace R] [IsTopologicalRing R]

/-- **The Iwahori `p`-valuation.** Let `R` be complete for the topology of the ideal `I = pR`, let
`p` not be a zero divisor in `R`, and let `p > m + 1`. On the matrices in
`GL_m(R)` which are upper unitriangular modulo `I`, the function
`ω(g) = min_{i, j} (v_p((g - 1)_{i j}) + (j - i) / m)` is a `p`-valuation, where
`v_p(x) = emultiplicity p x`. It is defined as the depth of `g - 1` for the Iwahori filtration,
divided by `m`.

The ideal is a separate argument so that the definition applies to `TauCeti.iwahoriOne (Fin m) R`,
the pro-`p` Iwahori subgroup, when `p` generates the maximal ideal of a local ring `R`. -/
noncomputable def iwahoriPValuation (hI : I = span {(p : R)}) (hadic : IsAdic I)
    [IsAdicComplete I R] (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p) :
    PValuation p (upperUnitriangularCongruenceSubgroup (Fin m) I) where
  toFun g := (iwahoriDepth I (g.val.val - 1) : ℝ≥0∞) / m
  eq_top_iff' g := by
    rw [iwahoriDepth_div_eq_top_iff, iwahoriDepth_eq_top_iff, sub_eq_zero, Units.val_eq_one,
      OneMemClass.coe_eq_one]
  inv_lt' g := by
    have hlt : (↑(p - 1 : ℕ) : ℝ≥0∞)⁻¹ < (m : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_lt_inv.mpr (Nat.cast_lt.mpr (by omega))
    refine hlt.trans_le ?_
    rw [← one_div, ← Nat.cast_one, natCast_div_le_iwahoriDepth_div_iff, Nat.cast_one]
    exact one_le_iwahoriDepth_sub_one_iff.mpr g.property
  min_le_mul_inv' g h := by
    have hmono : Monotone fun a : ℕ∞ ↦ (a : ℝ≥0∞) / m := fun _ _ hab ↦
      ENNReal.div_le_div_right (ENat.toENNReal_le.mpr hab) _
    rw [← hmono.map_min]
    exact hmono min_le_iwahoriDepth_mul_inv_sub_one
  add_le_commutator' g h := by
    rw [ENNReal.div_add_div_same, ← ENat.toENNReal_add]
    gcongr
    exact add_le_iwahoriDepth_commutatorElement_sub_one
      (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup g.property)
      (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup h.property)
  map_pow' g := by
    subst hI
    rw [Subgroup.coe_pow, iwahoriDepth_pow_sub_one hp0 hmp g.property, iwahoriDepth_add_div]
  hasBasis_nhds_one' := by
    refine (hasBasis_nhds_one_iwahoriFiltration hadic).to_hasBasis (fun k _ ↦ ?_) fun r hr ↦ ?_
    · exact ⟨(k + 1 : ℕ), ENNReal.natCast_ne_top _, fun g hg ↦
        antitone_iwahoriFiltration k.le_succ (mem_iwahoriFiltration_iff_sub_one_mem.mpr
          (mem_of_natCast_le_iwahoriDepth_div k.succ_ne_zero hg))⟩
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr
      exact ⟨m * N, trivial, fun g hg ↦ hN.le.trans
        (natCast_le_iwahoriDepth_div_of_mem (mem_iwahoriFiltration_iff_sub_one_mem.mp hg))⟩
  completeSpace := completeSpace_upperUnitriangularCongruenceSubgroup hadic

section Valuation

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)

/-- The value of the `p`-valuation at `g` is the depth of `g - 1` divided by `m`. The depth is
computed in terms of `emultiplicity p` by `TauCeti.iwahoriDepth_span_singleton`. -/
theorem iwahoriPValuation_apply (g : upperUnitriangularCongruenceSubgroup (Fin m) I) :
    iwahoriPValuation hI hadic hp0 hmp g = (iwahoriDepth I (g.val.val - 1) : ℝ≥0∞) / m :=
  (rfl)

/-- The filtration of the `p`-valuation at the weights `k / m` is the Iwahori filtration. -/
theorem natCast_div_le_iwahoriPValuation_iff {k : ℕ}
    (g : upperUnitriangularCongruenceSubgroup (Fin m) I) :
    (k : ℝ≥0∞) / m ≤ iwahoriPValuation hI hadic hp0 hmp g ↔ g.val ∈ iwahoriFiltration m I k := by
  rw [iwahoriPValuation_apply, natCast_div_le_iwahoriDepth_div_iff,
    natCast_le_iwahoriDepth_sub_one_iff
      (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup g.property)]

/-- The `p`-valuation is invariant under conjugation by the matrices which are upper triangular
modulo `I`, in particular by diagonal matrices with unit entries. -/
theorem iwahoriPValuation_conj {t : GL (Fin m) R}
    (ht : t ∈ upperTriangularCongruenceSubgroup (Fin m) I)
    {g g' : upperUnitriangularCongruenceSubgroup (Fin m) I} (h : g'.val = t * g.val * t⁻¹) :
    iwahoriPValuation hI hadic hp0 hmp g' = iwahoriPValuation hI hadic hp0 hmp g := by
  rw [iwahoriPValuation_apply, iwahoriPValuation_apply, h, iwahoriDepth_conj_sub_one ht]

/-- **Lazard's theorem**: the `p`-valuation on the matrices in `GL_m(R)` which are upper
unitriangular modulo `p` is saturated. -/
theorem isSaturated_iwahoriPValuation :
    (iwahoriPValuation hI hadic hp0 hmp : PValuation p _).IsSaturated := by
  subst hI
  rw [PValuation.isSaturated_iff]
  intro x hx
  -- the depth of `x - 1` is greater than `m`
  have hmx : ((1 + m : ℕ) : ℕ∞) ≤ iwahoriDepth (span {(p : R)}) (x.val.val - 1) := by
    rw [add_comm, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top m)]
    by_contra! hle
    refine hx.not_ge (le_trans (b := 1) ?_ ?_)
    · rw [iwahoriPValuation_apply]
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul, ← ENat.toENNReal_coe]
      exact ENat.toENNReal_le.mpr hle
    · rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast (by omega : p - 1 ≠ 0)))
        (.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast Nat.sub_le p 1
  rw [natCast_le_iwahoriDepth_iff (by omega), ← mem_iwahoriFiltration_iff_sub_one_mem] at hmx
  refine (iwahoriPValuation rfl hadic hp0 hmp).exists_pow_eq_of_forall_exists_le
    (S := {y | y ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _)})
      (fun a ha b hb ↦ commute_of_mem_centralizer_centralizer ha hb) fun r hr ↦ ?_
  -- a weight bound is a bound on the level
  obtain ⟨k, -, hk⟩ := ((hasBasis_nhds_one_iwahoriFiltration hadic).mem_iff).mp
    ((iwahoriPValuation rfl hadic hp0 hmp).hasBasis_nhds_one.mem_of_mem hr)
  obtain ⟨y, hy, hxy⟩ := exists_mem_centralizer_mul_inv_pow_mem
    (IsAdicComplete.le_jacobson _) hp0 hmp hmx k
  exact ⟨y, hy, (PValuation.mem_filtration _ _ _).mp
    (hk (antitone_iwahoriFiltration (by omega : k ≤ k + 1 + m) hxy))⟩

end Valuation

/-! ### The matrices of determinant one -/

section SpecialLinear

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)

omit [Fact p.Prime] in
/-- The matrices of determinant one which are upper unitriangular modulo `J` form a closed
subgroup. -/
private theorem isClosedEmbedding_subgroupComap_toGL [T0Space R] (J : Ideal R) :
    IsClosedEmbedding ((SpecialLinearGroup.toGL (n := Fin m) (R := R)).subgroupComap
      (upperUnitriangularCongruenceSubgroup (Fin m) J)) :=
  SpecialLinearGroup.isClosedEmbedding_toGL.restrictPreimage
    (upperUnitriangularCongruenceSubgroup (Fin m) J : Set (GL (Fin m) R))

/-- The `p`-valuation on the group of matrices in `SL_m(R)` which are upper unitriangular modulo
the ideal `I = pR`, the restriction of `TauCeti.iwahoriPValuation`. For `m = 2` its value is
computed in `TauCeti.iwahoriPValuationSL_fin_two_apply`. -/
noncomputable def iwahoriPValuationSL :
    PValuation p ((upperUnitriangularCongruenceSubgroup (Fin m) I).comap
      SpecialLinearGroup.toGL) :=
  have : T2Space R := hadic.isHausdorff_iff.mp inferInstance
  (iwahoriPValuation hI hadic hp0 hmp).comap _ (isClosedEmbedding_subgroupComap_toGL I)

theorem iwahoriPValuationSL_apply
    (g : (upperUnitriangularCongruenceSubgroup (Fin m) I).comap SpecialLinearGroup.toGL) :
    iwahoriPValuationSL hI hadic hp0 hmp g =
      iwahoriPValuation hI hadic hp0 hmp ⟨SpecialLinearGroup.toGL g.val, g.property⟩ :=
  PValuation.comap_apply _ _ _ _

/-- The filtration of the `p`-valuation on the matrices of determinant one at the weights `k / m` is
the Iwahori filtration. -/
theorem natCast_div_le_iwahoriPValuationSL_iff {k : ℕ}
    (g : (upperUnitriangularCongruenceSubgroup (Fin m) I).comap SpecialLinearGroup.toGL) :
    (k : ℝ≥0∞) / m ≤ iwahoriPValuationSL hI hadic hp0 hmp g ↔
      SpecialLinearGroup.toGL g.val ∈ iwahoriFiltration m I k := by
  rw [iwahoriPValuationSL_apply, natCast_div_le_iwahoriPValuation_iff]

/-- The `p`-valuation on the matrices of determinant one is invariant under conjugation by the
matrices in `GL_m(R)` which are upper triangular modulo `I`, in particular by diagonal matrices with
unit entries. -/
theorem iwahoriPValuationSL_conj {t : GL (Fin m) R}
    (ht : t ∈ upperTriangularCongruenceSubgroup (Fin m) I)
    {g g' : (upperUnitriangularCongruenceSubgroup (Fin m) I).comap SpecialLinearGroup.toGL}
    (h : SpecialLinearGroup.toGL g'.val = t * SpecialLinearGroup.toGL g.val * t⁻¹) :
    iwahoriPValuationSL hI hadic hp0 hmp g' = iwahoriPValuationSL hI hadic hp0 hmp g := by
  rw [iwahoriPValuationSL_apply, iwahoriPValuationSL_apply]
  exact iwahoriPValuation_conj hI hadic hp0 hmp ht h

omit [Fact p.Prime] [TopologicalSpace R] [IsTopologicalRing R] in
private theorem coe_subgroupComap_toGL {H : Subgroup (GL (Fin m) R)}
    (x : H.comap SpecialLinearGroup.toGL) :
    ((SpecialLinearGroup.toGL.subgroupComap H x : H) : GL (Fin m) R) =
      SpecialLinearGroup.toGL x.val :=
  rfl

/-- The `p`-valuation on the matrices of determinant one is saturated. -/
theorem isSaturated_iwahoriPValuationSL :
    (iwahoriPValuationSL hI hadic hp0 hmp : PValuation p _).IsSaturated := by
  have : T2Space R := hadic.isHausdorff_iff.mp inferInstance
  refine (isSaturated_iwahoriPValuation hI hadic hp0 hmp).comap
    (isClosedEmbedding_subgroupComap_toGL I) ?_
  rintro y ⟨x, hx⟩
  -- The determinant of `y` is a `p`-th root of unity congruent to `1`, hence is `1`: the scalar
  -- matrix with this entry is upper unitriangular modulo `I`, and the group of these matrices has
  -- no `p`-torsion.
  have hdet : GeneralLinearGroup.det y.val ^ p = 1 := by
    rw [← _root_.map_pow, ← Subgroup.coe_pow, ← hx, coe_subgroupComap_toGL,
      SpecialLinearGroup.coeToGL_det]
  have hdet1 : GeneralLinearGroup.det y.val = 1 := by
    rcases m.eq_zero_or_pos with rfl | hm
    · exact Units.ext Matrix.det_isEmpty
    have hmem : GeneralLinearGroup.scalar (Fin m) (GeneralLinearGroup.det y.val) ∈
        upperUnitriangularCongruenceSubgroup (Fin m) I := by
      refine mem_upperUnitriangularCongruenceSubgroup_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
      · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hji.ne']
      · simpa [Matrix.scalar_apply] using
          det_sub_one_mem_of_mem_upperUnitriangularCongruenceSubgroup y.property
    have hone := ((iwahoriPValuation hI hadic hp0 hmp).pow_eq_one_iff ⟨_, hmem⟩).mp
      (Subtype.ext (by
        rw [Subgroup.coe_pow, ← _root_.map_pow, hdet, _root_.map_one, Subgroup.coe_one]))
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact GeneralLinearGroup.scalar_injective (by simpa using congrArg Subtype.val hone)
  obtain ⟨s, hs⟩ : y.val ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin m) R →* _).range := by
    rwa [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
  refine ⟨⟨s, Subgroup.mem_comap.mpr (hs ▸ y.property)⟩, Subtype.ext ?_⟩
  rw [coe_subgroupComap_toGL, hs]

end SpecialLinear

/-! ### The case of `2 × 2` matrices -/

section FinTwo

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : 2 + 1 < p) {a b c d : R}

/-- **The `p`-valuation of the matrices in `GL₂(R)` which are upper unitriangular modulo `p`** at
`(1 + pa, b; pc, 1 + pd)` is the minimum of `1 + v(a)`, `1/2 + v(b)`, `1/2 + v(c)` and
`1 + v(d)`, where `v(x) = emultiplicity p x` is the multiplicity of `p` in `x`. -/
theorem iwahoriPValuation_fin_two_apply {g : upperUnitriangularCongruenceSubgroup (Fin 2) I}
    (hg : g.val.val = !![1 + p * a, b; p * c, 1 + p * d]) :
    iwahoriPValuation hI hadic hp0 hmp g =
      min (min (1 + (emultiplicity (p : R) a : ℝ≥0∞)) (2⁻¹ + (emultiplicity (p : R) b : ℝ≥0∞)))
        (min (2⁻¹ + (emultiplicity (p : R) c : ℝ≥0∞))
          (1 + (emultiplicity (p : R) d : ℝ≥0∞))) := by
  subst hI
  have hsub : !![1 + p * a, b; p * c, 1 + p * d] - 1 = !![(p : R) * a, b; p * c, p * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmono : Monotone fun e : ℕ∞ ↦ (e : ℝ≥0∞) / 2 := fun _ _ h ↦
    ENNReal.div_le_div_right (ENat.toENNReal_le.mpr h) _
  have hdiag (e : ℕ∞) : ((2 * (e + 1) : ℕ∞) : ℝ≥0∞) / 2 = 1 + e := by
    rw [ENat.toENNReal_mul, ENat.toENNReal_add]
    simp [ENNReal.mul_div_right_comm, ENNReal.div_self, add_comm]
  have hoff (e : ℕ∞) : ((2 * e + 1 : ℕ∞) : ℝ≥0∞) / 2 = 2⁻¹ + e := by
    rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENNReal.add_div]
    simp [ENNReal.mul_div_right_comm, ENNReal.div_self, add_comm]
  have hlow (e : ℕ∞) : 2 * (e + 1) - 1 = 2 * e + 1 := by
    cases e with
    | top => simp
    | coe n => norm_cast
  have hmul (x : R) : emultiplicity (p : R) (p * x) = emultiplicity (p : R) x + 1 :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hp0).left.emultiplicity_mul_self_left x
  rw [iwahoriPValuation_apply, hg, hsub, iwahoriDepth_span_singleton_fin_two, hmul, hmul, hmul,
    hlow, Nat.cast_ofNat, hmono.map_min, hmono.map_min, hmono.map_min, hdiag, hdiag, hoff, hoff]

/-- **The `p`-valuation of the matrices in `SL₂(R)` which are upper unitriangular modulo `p`** at
`(1 + pa, b; pc, 1 + pd)` is the minimum of `1 + v(a)`, `1/2 + v(b)`, `1/2 + v(c)` and
`1 + v(d)`, where `v(x) = emultiplicity p x` is the multiplicity of `p` in `x`. -/
theorem iwahoriPValuationSL_fin_two_apply
    {g : (upperUnitriangularCongruenceSubgroup (Fin 2) I).comap SpecialLinearGroup.toGL}
    (hg : g.val.val = !![1 + p * a, b; p * c, 1 + p * d]) :
    iwahoriPValuationSL hI hadic hp0 hmp g =
      min (min (1 + (emultiplicity (p : R) a : ℝ≥0∞)) (2⁻¹ + (emultiplicity (p : R) b : ℝ≥0∞)))
        (min (2⁻¹ + (emultiplicity (p : R) c : ℝ≥0∞))
          (1 + (emultiplicity (p : R) d : ℝ≥0∞))) := by
  rw [iwahoriPValuationSL_apply]
  exact iwahoriPValuation_fin_two_apply hI hadic hp0 hmp hg

end FinTwo

end TauCeti
