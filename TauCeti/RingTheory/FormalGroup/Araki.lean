/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Typical.Expansion
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Araki coefficients of the p-series

For a commutative formal group law, take successive coefficients of the residual after
subtracting the preceding terms of its `p`-series by the formal group law. For a `p`-typical
law over a ring in which all primes other than `p` are units, this gives the full Araki
expansion of the `p`-series as a formal-group sum in the degrees `p ^ i`. The formula
is stated coefficientwise using finite sums, which specify all coefficients of the infinite sum.

Over a `ℚ`-algebra the Araki coefficients are triangular in the logarithm: `a_n` is
`(p - p ^ (p ^ n)) ℓ_n` plus a function of `ℓ_k` and `a_k` for `k < n`, where `ℓ_k` is the
degree-`p ^ k` coefficient of the logarithm (`FormalGroup.arakiCoeff_sub_arakiCoeff`).

Araki's expansion also governs homomorphisms. Let `f : G → F` be a homomorphism of `p`-typical
laws, with `f(X) = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)`, and let `a_i` and `b_j` be the Araki coefficients
of `F` and `G`. Expanding both sides of `f([p]_G(X)) = [p]_F(f(X))` gives the identity
`∑^F_{i, j ≥ 0} t_i b_j ^ (p ^ i) X ^ (p ^ (i + j)) =`
`∑^F_{i, j ≥ 0} a_i t_j ^ (p ^ i) X ^ (p ^ (i + j))`
(`TauCeti.FormalGroupHom.coeff_sum_mul_arakiCoeff_pow_eq_coeff_sum_arakiCoeff_mul_pow`). For the
inverse of an isomorphism `t_0` is a unit, and for a strict isomorphism `t_0 = 1`; Ravenel states
the identity for the universal strict isomorphism of `p`-typical laws, where it determines the
right unit of the Hopf algebroid `(V, VT)`, and uses it for arbitrary isomorphisms to classify laws
of finite height over separably closed fields. In degree `p` it reads
`b_1 t_0 = a_1 t_0 ^ p + (p - p ^ p) t_1`
(`TauCeti.FormalGroupHom.arakiCoeff_one_mul_coeff_one_eq`).

## Main results

* `FormalGroup.coeff_nsmulSeries_eq_sum_arakiCoeff`: Araki's `p`-series formula.
* `FormalGroup.arakiCoeff_sub_arakiCoeff`: Araki coefficients are triangular in the logarithm.
* `FormalGroup.Curve.IsPTypical.coeff_nsmul_eq_coeff_sum_arakiCoeff_mul` and
  `TauCeti.FormalGroupHom.coeff_nsmul_mapCurve_eq_coeff_sum_mul_arakiCoeff`: the two expansions of
  `f([p]_G(X)) = [p]_F(f(X))`.
* `TauCeti.FormalGroupHom.coeff_sum_mul_arakiCoeff_pow_eq_coeff_sum_arakiCoeff_mul_pow`: Ravenel's
  Theorem A2.2.6 for homomorphisms of `p`-typical laws.

## References

* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A2,
  equations (A2.2.2) and (A2.2.4), Theorem A2.2.6 and the proof of Theorem A2.2.12.
-/

public section

open Finset
open PowerSeries (coeff)

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Araki coefficient in degree `p ^ n`, obtained from the residual of the `p`-series
after subtracting the formal-group sum of the previous terms: the `p`-typical expansion coefficients
of the curve `[p]_F(X)`. -/
noncomputable def arakiCoeff (F : FormalGroup R) {p : ℕ} (hp : p.Prime) (n : ℕ) : R :=
  (p • F.tautologicalCurve).pTypicalCoeff hp.ne_zero n

variable (F : FormalGroup R) {p : ℕ} (hp : p.Prime)

/-- The Araki coefficients are the `p`-typical expansion coefficients of the `p`-series. -/
theorem arakiCoeff_eq_pTypicalCoeff (n : ℕ) :
    F.arakiCoeff hp n = (p • F.tautologicalCurve).pTypicalCoeff hp.ne_zero n := (rfl)

/-- The first Araki coefficient is the linear coefficient of the `p`-series, namely `p`. -/
@[simp]
theorem arakiCoeff_zero : F.arakiCoeff hp 0 = (p : R) := by
  simp [arakiCoeff_eq_pTypicalCoeff, Curve.toPowerSeries_nsmul]

/-- Araki coefficients commute with base change. -/
@[simp]
theorem map_arakiCoeff (φ : R →+* S) (n : ℕ) :
    φ (F.arakiCoeff hp n) = (F.map φ).arakiCoeff hp n := by
  simp only [arakiCoeff_eq_pTypicalCoeff, Curve.map_pTypicalCoeff, map_nsmul,
    map_tautologicalCurve]

variable [F.IsComm]

/-- The coefficient recursion for the formal-group expansion of the `p`-series. -/
theorem arakiCoeff_eq_coeff_sub_sum (n : ℕ) :
    F.arakiCoeff hp n = coeff (p ^ n)
      (p • F.tautologicalCurve -
        ∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
          (F.arakiCoeff hp j)).toPowerSeries :=
  Curve.pTypicalCoeff_eq_coeff_sub_sum _ _ n

/-- **Araki's `p`-series formula.** In degrees below `p ^ n`, the `p`-series is the sum
in `F` of the monomials `a_j X ^ (p ^ j)` for `j < n`, where `a_j` are the Araki
coefficients of `F`. -/
theorem coeff_nsmulSeries_eq_sum_arakiCoeff (hF : F.IsPTypical p)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {n k : ℕ} (hk : k < p ^ n) :
    coeff k (F.nsmulSeries p) = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (F.arakiCoeff hp j)).toPowerSeries := by
  simp only [arakiCoeff_eq_pTypicalCoeff,
    ← (hF.tautologicalCurve.nsmul p).coeff_eq_coeff_sum_pTypicalCoeff hF hp hunit hk,
    Curve.toPowerSeries_nsmul, toPowerSeries_tautologicalCurve, PowerSeries.X_subst]

/-- **Araki's logarithm recursion.** Writing `ℓ_i` for the degree-`p ^ i` coefficient
of the logarithm and `a_i` for the Araki coefficients, this is
`p * ℓ_n = ∑_{j = 0}^n ℓ_(n-j) * a_j ^ (p ^ (n-j))`. -/
theorem natCast_mul_coeff_log_eq_sum_arakiCoeff [Algebra ℚ R] (hF : F.IsPTypical p) (n : ℕ) :
    (p : R) * coeff (p ^ n) F.log =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log * F.arakiCoeff hp j ^ (p ^ (n - j)) := by
  let L : F.Curve →+ PowerSeries R := Curve.additiveToPowerSeriesHom.comp F.logHom.mapCurve
  have hL (γ : F.Curve) : L γ = PowerSeries.subst γ.toPowerSeries F.log := by
    rw [AddMonoidHom.comp_apply, Curve.additiveToPowerSeriesHom_apply,
      TauCeti.FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries]
  let t := p • F.tautologicalCurve
  let m (j : ℕ) := F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (F.arakiCoeff hp j)
  have ht : t.toPowerSeries = F.nsmulSeries p := by
    rw [Curve.toPowerSeries_nsmul, toPowerSeries_tautologicalCurve, PowerSeries.X_subst]
  have hunit (q : ℕ) (hq : q.Prime) (_ : q ≠ p) : IsUnit (q : R) := by
    have hu : IsUnit (q : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hq.ne_zero)
    simpa only [map_natCast] using hu.map (algebraMap ℚ R)
  have h : coeff (p ^ n) (L t) = coeff (p ^ n) (L (∑ j ∈ range (n + 1), m j)) := by
    simp only [L, AddMonoidHom.comp_apply, Curve.additiveToPowerSeriesHom_apply]
    apply TauCeti.FormalGroupHom.coeff_mapCurve_congr
    intro i hi
    rw [ht]
    exact F.coeff_nsmulSeries_eq_sum_arakiCoeff hp hF hunit
      (hi.trans_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)))
  rw [hL, ht, subst_nsmulSeries_log, map_nsmul, nsmul_eq_mul, map_sum, map_sum] at h
  refine h.trans (sum_congr rfl fun j hj ↦ ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjp : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hs : (PowerSeries.expand (p ^ j) hjp
      (PowerSeries.rescale (F.arakiCoeff hp j) F.log)) =
      PowerSeries.subst (m j).toPowerSeries F.log := by
    simp only [PowerSeries.expand_apply, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (.smul_X' _) (.X_pow hjp), m, toPowerSeries_monomialCurve,
      PowerSeries.subst_smul (.X_pow hjp), PowerSeries.subst_X (.X_pow hjp)]
  have hpow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hjn]
  rw [hL, ← hs, hpow, PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, mul_comm]


/-- **The Araki coefficients are triangular in the logarithm.** Let `F` and `G` be `p`-typical laws
over a `ℚ`-algebra whose logarithms agree in the degrees `p ^ k` for `k < n`. Then
`a_n(F) - a_n(G) = (p - p ^ (p ^ n)) (ℓ_n(F) - ℓ_n(G))`, where `ℓ_n` is the degree-`p ^ n`
coefficient of the logarithm. In particular `a_n(F) = a_n(G)` when the logarithms also agree in
degree `p ^ n`. -/
theorem arakiCoeff_sub_arakiCoeff [Algebra ℚ R] (hF : F.IsPTypical p) (G : FormalGroup R)
    [G.IsComm] (hG : G.IsPTypical p) {n : ℕ}
    (h : ∀ k < n, coeff (p ^ k) F.log = coeff (p ^ k) G.log) :
    F.arakiCoeff hp n - G.arakiCoeff hp n =
      ((p : R) - (p : R) ^ p ^ n) * (coeff (p ^ n) F.log - coeff (p ^ n) G.log) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    -- split off the terms `j = m + 1` and `j = 0` of Araki's logarithm recursion
    have key (H : FormalGroup R) [H.IsComm] (hH : H.IsPTypical p) :
        ((p : R) - (p : R) ^ p ^ (m + 1)) * coeff (p ^ (m + 1)) H.log = H.arakiCoeff hp (m + 1) +
          ∑ j ∈ range m, coeff (p ^ (m - j)) H.log * H.arakiCoeff hp (j + 1) ^ p ^ (m - j) := by
      have e := H.natCast_mul_coeff_log_eq_sum_arakiCoeff hp hH (m + 1)
      rw [sum_range_succ, sum_range_succ'] at e
      simp only [Nat.sub_self, pow_zero, coeff_one_log, pow_one, one_mul, Nat.sub_zero,
        arakiCoeff_zero, Nat.add_sub_add_right] at e
      linear_combination e
    -- the lower Araki coefficients agree by induction
    have ha (j : ℕ) (hj : j ≤ m) : F.arakiCoeff hp j = G.arakiCoeff hp j := by
      have := ih j (by omega) fun k hk ↦ h k (by omega)
      rwa [h j (by omega), sub_self, mul_zero, sub_eq_zero] at this
    have hs : ∑ j ∈ range m, coeff (p ^ (m - j)) F.log * F.arakiCoeff hp (j + 1) ^ p ^ (m - j) =
        ∑ j ∈ range m, coeff (p ^ (m - j)) G.log * G.arakiCoeff hp (j + 1) ^ p ^ (m - j) :=
      sum_congr rfl fun j hj ↦ by
        rw [h _ (by omega), ha _ (by have := mem_range.1 hj; omega)]
    linear_combination key G hG - key F hF - hs

/-! ### Ravenel's Theorem A2.2.6 for homomorphisms of `p`-typical laws -/

section Hom

variable {F}

/-- Substituting `c X ^ (p ^ j)` into a curve which agrees below degree `p ^ m` with
`∑^F_{i < m} s_i X ^ (p ^ i)` gives a curve which agrees below degree `p ^ (m + j)` with
`∑^F_{i < m} s_i c ^ (p ^ i) X ^ (p ^ (i + j))`. -/
private theorem coeff_verschiebungCurve_homothetyCurve_eq_coeff_sum {γ : F.Curve} {m : ℕ}
    (s : ℕ → R) (hγ : ∀ k < p ^ m, coeff k γ.toPowerSeries = coeff k
      (∑ i ∈ range m, F.monomialCurve (p ^ i) (pow_ne_zero i hp.ne_zero) (s i)).toPowerSeries)
    (c : R) (j : ℕ) {k : ℕ} (hk : k < p ^ (m + j)) :
    coeff k (F.verschiebungCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (F.homothetyCurve c γ)).toPowerSeries =
      coeff k (∑ i ∈ range m, F.monomialCurve (p ^ (i + j)) (pow_ne_zero _ hp.ne_zero)
        (s i * c ^ p ^ i)).toPowerSeries := by
  have hsum : ∑ i ∈ range m, F.monomialCurve (p ^ (i + j)) (pow_ne_zero _ hp.ne_zero)
        (s i * c ^ p ^ i) =
      F.verschiebungCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (F.homothetyCurve c
        (∑ i ∈ range m, F.monomialCurve (p ^ i) (pow_ne_zero i hp.ne_zero) (s i))) := by
    simp only [map_sum, homothetyCurve_monomialCurve, verschiebungCurve_monomialCurve]
    exact sum_congr rfl fun i _ ↦ Curve.ext (by simp [pow_add])
  have hkj : k / p ^ j < p ^ m :=
    Nat.div_lt_of_lt_mul (by rwa [← pow_add, add_comm])
  rw [hsum]
  refine F.coeff_verschiebungCurve_congr _ _ fun i hi ↦ ?_
  simp only [toPowerSeries_homothetyCurve, PowerSeries.coeff_rescale, hγ i (hi.trans_lt hkj)]

/-- The step shared by both expansions of `f([p]_G(X)) = [p]_F(f(X))`: if each curve `δ_j` is the
formal-group sum `∑^F_{i ≥ 0} s_(j, i) X ^ (p ^ i)`, then `∑^F_{j < n} δ_j(c_j X ^ (p ^ j))` agrees
below degree `p ^ n` with `∑^F_{j < n} ∑^F_{i < n - j} s_(j, i) c_j ^ (p ^ i) X ^ (p ^ (i + j))`. -/
private theorem coeff_sum_verschiebungCurve_homothetyCurve_eq_coeff_sum
    (δ : ℕ → F.Curve) (s : ℕ → ℕ → R)
    (hδ : ∀ j m k, k < p ^ m → coeff k (δ j).toPowerSeries = coeff k
      (∑ i ∈ range m, F.monomialCurve (p ^ i) (pow_ne_zero i hp.ne_zero) (s j i)).toPowerSeries)
    (c : ℕ → R) {n k : ℕ} (hk : k < p ^ n) :
    coeff k (∑ j ∈ range n, F.verschiebungCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (F.homothetyCurve (c j) (δ j))).toPowerSeries =
      coeff k (∑ j ∈ range n, ∑ i ∈ range (n - j), F.monomialCurve (p ^ (i + j))
        (pow_ne_zero _ hp.ne_zero) (s j i * c j ^ p ^ i)).toPowerSeries :=
  Curve.coeff_sum_congr _ fun j hj i hi ↦
    coeff_verschiebungCurve_homothetyCurve_eq_coeff_sum hp (s j) (hδ j (n - j)) (c j) j
      (by rw [Nat.sub_add_cancel (mem_range.mp hj).le]; omega)

/-- **The `p`-series of a `p`-typical curve.** Let `γ = ∑^F_{j ≥ 0} t_j X ^ (p ^ j)` be a
`p`-typical curve on a `p`-typical law `F` over a ring in which every prime `q ≠ p` is invertible,
and let `a_i` be the Araki coefficients of `F`. Then
`[p]_F(γ(X)) = ∑^F_{i, j ≥ 0} a_i t_j ^ (p ^ i) X ^ (p ^ (i + j))`: below degree `p ^ n` it agrees
with the formal-group sum of the terms with `i + j < n`. -/
theorem Curve.IsPTypical.coeff_nsmul_eq_coeff_sum_arakiCoeff_mul (hF : F.IsPTypical p)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p)
    {n k : ℕ} (hk : k < p ^ n) :
    coeff k (p • γ).toPowerSeries = coeff k (∑ j ∈ range n, ∑ i ∈ range (n - j),
      F.monomialCurve (p ^ (i + j)) (pow_ne_zero _ hp.ne_zero)
        (F.arakiCoeff hp i * γ.pTypicalCoeff hp.ne_zero j ^ p ^ i)).toPowerSeries := by
  -- expand `γ` inside `[p]_F`, then expand `[p]_F` inside each term `t_j X ^ (p ^ j)`
  have hexp : p • ∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (γ.pTypicalCoeff hp.ne_zero j) =
      ∑ j ∈ range n, F.verschiebungCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (F.homothetyCurve (γ.pTypicalCoeff hp.ne_zero j) (p • F.tautologicalCurve)) := by
    simp only [map_nsmul, monomialCurve_eq_verschiebungCurve_homothetyCurve, smul_sum]
  have hγn : coeff k (p • γ).toPowerSeries = coeff k (p • ∑ j ∈ range n,
      F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (γ.pTypicalCoeff hp.ne_zero j)).toPowerSeries := by
    simp only [← TauCeti.FormalGroupHom.nsmulHom_mapCurve]
    exact TauCeti.FormalGroupHom.coeff_mapCurve_congr _ fun i hi ↦
      hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hp hunit (hi.trans_lt hk)
  rw [hγn, hexp]
  refine coeff_sum_verschiebungCurve_homothetyCurve_eq_coeff_sum hp _ _ (fun _ m l hl ↦ ?_) _ hk
  rw [Curve.toPowerSeries_nsmul, toPowerSeries_tautologicalCurve, PowerSeries.X_subst]
  exact F.coeff_nsmulSeries_eq_sum_arakiCoeff hp hF hunit hl

end Hom

end FormalGroup

namespace TauCeti.FormalGroupHom

open FormalGroup

variable {R : Type*} [CommRing R] {F G : FormalGroup R} [F.IsComm] [G.IsComm] {p : ℕ}
  (hp : p.Prime)

/-- **The image of the `p`-series under a homomorphism of `p`-typical laws.** Let `f : G → F` be a
homomorphism of `p`-typical laws over a ring in which every prime `q ≠ p` is invertible, with
`f(X) = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)`, and let `b_j` be the Araki coefficients of `G`. Then
`f([p]_G(X)) = ∑^F_{i, j ≥ 0} t_i b_j ^ (p ^ i) X ^ (p ^ (i + j))`: below degree `p ^ n` it agrees
with the formal-group sum of the terms with `i + j < n`. -/
theorem coeff_nsmul_mapCurve_eq_coeff_sum_mul_arakiCoeff (f : FormalGroupHom G F)
    (hF : F.IsPTypical p) (hG : G.IsPTypical p)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {n k : ℕ} (hk : k < p ^ n) :
    coeff k (p • f.mapCurve G.tautologicalCurve).toPowerSeries =
      coeff k (∑ j ∈ range n, ∑ i ∈ range (n - j), F.monomialCurve (p ^ (i + j))
        (pow_ne_zero _ hp.ne_zero) ((f.mapCurve G.tautologicalCurve).pTypicalCoeff hp.ne_zero i *
          G.arakiCoeff hp j ^ p ^ i)).toPowerSeries := by
  set γ := f.mapCurve G.tautologicalCurve
  have hγ : γ.IsPTypical p := hG.tautologicalCurve.mapCurve f
  -- expand `[p]_G` inside `f`, then expand `f` inside each term `b_j X ^ (p ^ j)`
  have hexp : f.mapCurve (∑ j ∈ range n, G.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (G.arakiCoeff hp j)) =
      ∑ j ∈ range n, F.verschiebungCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (F.homothetyCurve (G.arakiCoeff hp j) γ) := by
    simp only [map_sum, monomialCurve_eq_verschiebungCurve_homothetyCurve,
      mapCurve_verschiebungCurve, mapCurve_homothetyCurve, γ]
  have hpn : coeff k (p • γ).toPowerSeries = coeff k (f.mapCurve (∑ j ∈ range n,
      G.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (G.arakiCoeff hp j))).toPowerSeries := by
    rw [← map_nsmul]
    refine coeff_mapCurve_congr _ fun i hi ↦ ?_
    rw [Curve.toPowerSeries_nsmul, toPowerSeries_tautologicalCurve, PowerSeries.X_subst]
    exact G.coeff_nsmulSeries_eq_sum_arakiCoeff hp hG hunit (hi.trans_lt hk)
  rw [hpn, hexp]
  exact coeff_sum_verschiebungCurve_homothetyCurve_eq_coeff_sum hp (fun _ ↦ γ) (fun _ ↦ _)
    (fun _ _ _ hl ↦ hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hp hunit hl) _ hk

/-- **Ravenel's Theorem A2.2.6 for homomorphisms of `p`-typical laws.** Let `f : G → F` be a
homomorphism of `p`-typical laws over a ring in which every prime `q ≠ p` is invertible, with
`f(X) = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)`, and let `a_i` and `b_j` be the Araki coefficients of `F` and
`G`. Then `∑^F_{i, j ≥ 0} t_i b_j ^ (p ^ i) X ^ (p ^ (i + j))` equals
`∑^F_{i, j ≥ 0} a_i t_j ^ (p ^ i) X ^ (p ^ (i + j))`, both sides being
`f([p]_G(X)) = [p]_F(f(X))`. The identity is stated below degree `p ^ n`, where each side agrees
with the formal-group sum of its terms with `i + j < n`.

For an isomorphism `e : F ≅ G`, applied to `f = e⁻¹` (whose `t_0` is then a unit), this is the
identity by which Ravenel computes the right unit of the Hopf algebroid `(V, VT)` and solves for
isomorphisms between laws of equal height. -/
theorem coeff_sum_mul_arakiCoeff_pow_eq_coeff_sum_arakiCoeff_mul_pow (f : FormalGroupHom G F)
    (hF : F.IsPTypical p) (hG : G.IsPTypical p)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {n k : ℕ} (hk : k < p ^ n) :
    coeff k (∑ j ∈ range n, ∑ i ∈ range (n - j), F.monomialCurve (p ^ (i + j))
        (pow_ne_zero _ hp.ne_zero) ((f.mapCurve G.tautologicalCurve).pTypicalCoeff hp.ne_zero i *
          G.arakiCoeff hp j ^ p ^ i)).toPowerSeries =
      coeff k (∑ j ∈ range n, ∑ i ∈ range (n - j), F.monomialCurve (p ^ (i + j))
        (pow_ne_zero _ hp.ne_zero) (F.arakiCoeff hp i *
          (f.mapCurve G.tautologicalCurve).pTypicalCoeff hp.ne_zero j ^ p ^ i)).toPowerSeries :=
  (f.coeff_nsmul_mapCurve_eq_coeff_sum_mul_arakiCoeff hp hF hG hunit hk).symm.trans
    ((hG.tautologicalCurve.mapCurve f).coeff_nsmul_eq_coeff_sum_arakiCoeff_mul hp hF hunit hk)

/-- **Ravenel's Theorem A2.2.6 in degree `p`.** Let `f : G → F` be a homomorphism of `p`-typical
laws over a ring in which every prime `q ≠ p` is invertible, with
`f(X) = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)`, and let `a_1` and `b_1` be the first Araki coefficients of
`F` and `G`. Then `b_1 t_0 = a_1 t_0 ^ p + (p - p ^ p) t_1`, where `t_0` is the linear coefficient
of `f`. For a strict `f` this reads `b_1 = a_1 + (p - p ^ p) t_1`, the shape of Ravenel's
right-unit formula `η_R(v_1) = v_1 + (p - p ^ p) t_1` for Araki's first generator. -/
theorem arakiCoeff_one_mul_coeff_one_eq (f : FormalGroupHom G F) (hF : F.IsPTypical p)
    (hG : G.IsPTypical p) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    G.arakiCoeff hp 1 * coeff 1 f.toPowerSeries =
      F.arakiCoeff hp 1 * coeff 1 f.toPowerSeries ^ p +
        ((p : R) - (p : R) ^ p) * (f.mapCurve G.tautologicalCurve).pTypicalCoeff hp.ne_zero 1 := by
  have ht₀ : (f.mapCurve G.tautologicalCurve).pTypicalCoeff hp.ne_zero 0 =
      coeff 1 f.toPowerSeries := by
    simp
  have h := f.coeff_sum_mul_arakiCoeff_pow_eq_coeff_sum_arakiCoeff_mul_pow hp hF hG hunit
    (n := 2) (k := p) (by simpa using Nat.pow_lt_pow_right hp.one_lt one_lt_two)
  -- in degree `p`, a formal-group sum with two summands of order at least `p` is additive
  have hadd (A B C : F.Curve) (hB : ∀ i < p, coeff i B.toPowerSeries = 0)
      (hC : ∀ i < p, coeff i C.toPowerSeries = 0) :
      coeff p (A + B + C).toPowerSeries =
        coeff p A.toPowerSeries + coeff p B.toPowerSeries + coeff p C.toPowerSeries := by
    rw [Curve.coeff_add_of_forall_lt_coeff_eq_zero _ _ hp.ne_zero le_rfl hC,
      Curve.coeff_add_of_forall_lt_coeff_eq_zero _ _ hp.ne_zero le_rfl hB]
    simp
  have hmono (m : ℕ) (hm : m ≠ 0) (c : R) (hpm : p ≤ m) :
      ∀ i < p, coeff i (F.monomialCurve m hm c).toPowerSeries = 0 := fun i hi ↦ by
    simp [PowerSeries.coeff_X_pow, (hi.trans_le hpm).ne]
  simp only [sum_range_succ, sum_range_zero, _root_.zero_add, Nat.sub_zero] at h
  rw [hadd _ _ _ (hmono _ _ _ (by simp)) (hmono _ _ _ (by simp)),
    hadd _ _ _ (hmono _ _ _ (by simp)) (hmono _ _ _ (by simp))] at h
  simp only [toPowerSeries_monomialCurve, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, ht₀,
    arakiCoeff_zero] at h
  simp [hp.ne_one, -mapCurve_tautologicalCurve] at h
  linear_combination h

end TauCeti.FormalGroupHom
