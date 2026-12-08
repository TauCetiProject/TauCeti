/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Valuation
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Teichmuller.Valuation
import TauCeti.RingTheory.WittVector.Units

/-!
# The integral approximation lemma

Let `A` be an integral perfectoid ring with tilt `A♭ = PreTilt A p` and sharp map
`x ↦ x♯ = x.untilt`. Every element of `A` is approximated by a sharp, uniformly over all
continuous valuations of `A` bounded by `1`: for `a ∈ A` and `m ≥ 0` there is `a' ∈ A♭` with

`v(a - a'♯) ≤ v(p) · max(v(a'♯), v(p) ^ m)`

for every valuation `v ≤ 1` on `A` continuous for the `p`-adic topology
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_valuation_sub_untilt_le`). The element `a'`
does not depend on `v`. For `A` with the `ϖ`-adic topology, where `ϖ ^ p ∣ p`, this gives the
bound `v(p) · max(v(a'♯), v(ϖ) ^ (p m))` for every continuous valuation `v ≤ 1`
(`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_approximation`), which is the integral
approximation lemma of Česnavičius–Scholze.

The proof follows theirs. Write `ker θ = (ξ)` with `ξ = [P] + p u` and `u` a unit of `W(A♭)`, so
that `P♯` is a unit multiple of `p`. Starting from a lift `z₀ ∈ W(A♭)` of `a`, write
`zₙ = [xₙ] + p sₙ` and put `zₙ₊₁ = [xₙ] - [P] u⁻¹ sₙ`; every `zₙ` is a lift of `a`. For a fixed
valuation `v`, the Teichmüller coordinates of `zₙ` are bounded under `x ↦ v(x♯)` by
`max(v(xₙ♯), v(p) ^ n)`: the bounds on Teichmüller coordinates are ultrametric and
submultiplicative (`WittVector.valuation_teichmullerCoeff_add_le`,
`WittVector.valuation_teichmullerCoeff_mul_le`), and once `v(xₙ♯)` exceeds `v(p) ^ (n + 1)` it
stays constant. Then `a - xₘ♯ = p θ(sₘ)`, and `θ` respects such bounds for continuous `v`
(`Valuation.map_fontaineTheta_le`).

## Main results

* `Valuation.map_fontaineTheta_le`: for `v` continuous for the `p`-adic topology, a bound on the
  values of the sharps of the Teichmüller coordinates of `z ∈ W(A♭)` bounds `v(θ z)`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_valuation_sub_untilt_le`: the approximation
  lemma for valuations continuous for the `p`-adic topology.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_approximation`: the approximation lemma for
  continuous valuations on `A` with the `ϖ`-adic topology.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024),
  Lemma 2.3.1 and its proof.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), Corollary 6.7 (i), the
  corresponding statement for perfectoid Tate rings.
-/

public section

open Ideal WittVector

universe u

namespace Valuation

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
  {v : Valuation A Γ₀}

omit [Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- A valuation with nontrivial values that is continuous for the `p`-adic topology takes a value
smaller than `1` at `p`. -/
private theorem map_natCast_lt_one [Nontrivial Γ₀]
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) : v p < 1 := by
  obtain ⟨n, hn⟩ := hv 1 (by simp)
  have hpn : v p ^ n < 1 := by simpa using hn 1
  by_contra! h
  exact (one_le_pow_of_one_le' h n).not_gt hpn

/-- **`θ` respects bounds on Teichmüller coordinates.** Let `v` be a valuation on `A` continuous
for the `p`-adic topology. If the Teichmüller coordinates `zₙ` of `z ∈ W(A♭)` satisfy
`v(zₙ♯) ≤ γ` for all `n`, then `v(θ z) ≤ γ`. -/
theorem map_fontaineTheta_le
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b)
    {z : WittVector p (PreTilt A p)} {γ : Γ₀} (hz : ∀ n, v (z.teichmullerCoeff n).untilt ≤ γ) :
    v (fontaineTheta A p z) ≤ γ := by
  by_contra! hlt
  -- `θ z` is a finite sum of terms `zᵢ♯ pⁱ` of value at most `γ`, up to a multiple of `p ^ n`
  -- whose value is smaller than `v (θ z)`
  obtain ⟨n, hn⟩ := hv _ (zero_le.trans_lt hlt).ne'
  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul z n
  refine (max_lt hlt (hn (fontaineTheta A p b))).not_ge ?_
  conv_lhs => rw [hb]
  rw [map_add, map_sum, map_mul, map_pow, map_natCast]
  refine (v.map_add _ _).trans (max_le_max (v.map_sum_le fun i _ ↦ ?_) le_rfl)
  rw [map_mul, map_pow, map_natCast, fontaineTheta_teichmuller, map_mul, map_pow]
  have : Nontrivial Γ₀ := nontrivial_of_lt _ _ hlt
  exact (mul_le_of_le_one_right' (pow_le_one' (map_natCast_lt_one hv).le _)).trans (hz i)

end Valuation

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- `ker θ` contains `[P] + p u` for a unit `u` of `W(A♭)`; equivalently `P♯ = -p θ(u)`. -/
private theorem exists_untilt_eq_neg_mul :
    ∃ (P : PreTilt A p) (u : WittVector p (PreTilt A p)), IsUnit u ∧
      P.untilt = -(p * fontaineTheta A p u) := by
  obtain ⟨ξ, hξ, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  obtain ⟨u, hξu, hu⟩ := exists_eq_teichmuller_add_natCast_mul ξ
  refine ⟨ξ.teichmullerCoeff 0, u, isUnit_iff_isUnit_coeff_zero.mpr ?_, ?_⟩
  · -- `u₀ = ξ₁`, whose `p`-th power is the unit `ξ.coeff 1`
    rw [← teichmullerCoeff_zero, hu, ← isUnit_pow_iff (pow_ne_zero 1 hp.out.ne_zero),
      teichmullerCoeff_pow]
    simpa using isDistinguished_iff.mp hξ
  · have h0 : fontaineTheta A p ξ = 0 := RingHom.mem_ker.mp (hker ▸ mem_span_singleton_self ξ)
    rw [hξu, map_add, map_mul, map_natCast, fontaineTheta_teichmuller] at h0
    exact eq_neg_of_add_eq_zero_left h0

/-- One step of the approximation: from a lift `z = [x] + p s` of an element of `A`, the lift
`z' = [x] - [P] u⁻¹ s` has Teichmüller coordinates bounded by `max(v♭(x), v(p) γ)` whenever those
of `z` are bounded by `γ`, and its zeroth coordinate differs from `x` by at most `v(p) γ`. -/
private theorem exists_fontaineTheta_eq (z : WittVector p (PreTilt A p)) :
    ∃ z' : WittVector p (PreTilt A p), fontaineTheta A p z' = fontaineTheta A p z ∧
      ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
        (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b),
        (∀ x, v x ≤ 1) → ∀ γ : Γ₀, (∀ n, v.preTilt hv (z.teichmullerCoeff n) ≤ γ) →
          (∀ n, v.preTilt hv (z'.teichmullerCoeff n) ≤
            max (v.preTilt hv (z.teichmullerCoeff 0)) (v p * γ)) ∧
          v.preTilt hv (z'.teichmullerCoeff 0 - z.teichmullerCoeff 0) ≤ v p * γ := by
  obtain ⟨P, u, hu, hP⟩ := exists_untilt_eq_neg_mul (p := p) (A := A)
  obtain ⟨s, hzs, hs⟩ := exists_eq_teichmuller_add_natCast_mul z
  set t := -(↑hu.unit⁻¹ : WittVector p (PreTilt A p)) * s
  refine ⟨teichmuller p (z.teichmullerCoeff 0) + teichmuller p P * t, ?_,
    fun Γ₀ _ v hv hle γ hz ↦ ?_⟩
  · have hinv : fontaineTheta A p u * fontaineTheta A p ↑hu.unit⁻¹ = 1 := by
      rw [← map_mul, hu.mul_val_inv, map_one]
    have hθz := congrArg (fontaineTheta A p) hzs
    simp only [map_add, map_mul, map_natCast, fontaineTheta_teichmuller] at hθz
    simp only [t, map_add, map_mul, map_neg, fontaineTheta_teichmuller, hP, hθz]
    linear_combination (p * fontaineTheta A p s) * hinv
  set w := v.preTilt hv
  -- `P♯` is a unit multiple of `p`, so `v♭(P) = v(p)`
  have hwP : w P = v p := Valuation.preTilt_eq_of_associated hle
    (Associated.symm ⟨(hu.map (fontaineTheta A p)).neg.unit, by
      rw [IsUnit.unit_spec, hP, mul_neg]⟩)
  have hs' (n : ℕ) : w (s.teichmullerCoeff n) ≤ γ := hs n ▸ hz (n + 1)
  have ht (n : ℕ) : w (t.teichmullerCoeff n) ≤ 1 * γ :=
    valuation_teichmullerCoeff_mul_le w (fun i _ ↦ Valuation.preTilt_le_one hle _)
      (fun i _ ↦ hs' i) n le_rfl
  have hPt (n : ℕ) : w ((teichmuller p P * t).teichmullerCoeff n) ≤ v p * γ := by
    rw [teichmullerCoeff_teichmuller_mul, map_mul, hwP, ← one_mul γ]
    exact mul_le_mul_right (ht n) _
  refine ⟨fun n ↦ valuation_teichmullerCoeff_add_le w (n := n) (fun i _ ↦ ?_)
    (fun i _ ↦ (hPt i).trans (le_max_right _ _)) n le_rfl, ?_⟩
  · rw [teichmullerCoeff_teichmuller]
    split_ifs with hi
    · exact le_max_left _ _
    · simp
  · have h0 : (teichmuller p (z.teichmullerCoeff 0) + teichmuller p P * t).teichmullerCoeff 0 =
        z.teichmullerCoeff 0 + (teichmuller p P * t).teichmullerCoeff 0 := by
      simp only [teichmullerCoeff_zero, add_coeff_zero, teichmuller_coeff_zero]
    rw [h0, add_sub_cancel_left]
    exact hPt 0

/-- The lifts of the approximation: some lift `z` of `a` has Teichmüller coordinates bounded by
`max(v♭(z₀), v(p) ^ m)` for every continuous valuation `v ≤ 1`. -/
private theorem exists_fontaineTheta_eq_forall_le (a : A) (m : ℕ) :
    ∃ z : WittVector p (PreTilt A p), fontaineTheta A p z = a ∧
      ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
        (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b),
        (∀ x, v x ≤ 1) → ∀ n, v.preTilt hv (z.teichmullerCoeff n) ≤
          max (v.preTilt hv (z.teichmullerCoeff 0)) (v p ^ m) := by
  induction m with
  | zero =>
    obtain ⟨z, rfl⟩ := surjective_fontaineTheta (p := p) a
    exact ⟨z, rfl, fun Γ₀ _ v hv hle n ↦
      (Valuation.preTilt_le_one hle _).trans (by rw [pow_zero]; exact le_max_right _ _)⟩
  | succ m ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨z', hθ, hz'⟩ := exists_fontaineTheta_eq z
    refine ⟨z', hθ, fun Γ₀ _ v hv hle ↦ ?_⟩
    set w := v.preTilt hv
    obtain ⟨hbound, hdiff⟩ := hz' Γ₀ v hv hle _ (hz Γ₀ v hv hle)
    have hp1 : v p < 1 := Valuation.map_natCast_lt_one hv
    rcases le_or_gt (w (z.teichmullerCoeff 0)) (v p ^ (m + 1)) with h | h
    · -- the zeroth coordinate is small: the bound improves by a factor `v(p)`
      intro n
      refine (hbound n).trans (le_max_of_le_right (max_le h ?_))
      rw [pow_succ']
      refine mul_le_mul_right (max_le ?_ le_rfl) _
      exact h.trans (pow_le_pow_right_of_le_one' hp1.le m.le_succ)
    · -- the zeroth coordinate is large: its value no longer changes
      have hlt : v p * max (w (z.teichmullerCoeff 0)) (v p ^ m) < w (z.teichmullerCoeff 0) := by
        rcases max_cases (w (z.teichmullerCoeff 0)) (v p ^ m) with ⟨hM, -⟩ | ⟨hM, -⟩ <;>
          rw [hM]
        · exact mul_lt_of_lt_one_left (zero_le.trans_lt h) hp1
        · rwa [← pow_succ']
      have hx : w (z'.teichmullerCoeff 0) = w (z.teichmullerCoeff 0) :=
        w.map_eq_of_sub_lt (hdiff.trans_lt hlt)
      intro n
      refine (hbound n).trans ?_
      rw [max_eq_left hlt.le, ← hx]
      exact le_max_left _ _

/-- **The integral approximation lemma**, for valuations continuous for the `p`-adic topology
(Česnavičius–Scholze, Lemma 2.3.1). Let `A` be integral perfectoid, `a ∈ A` and `m ≥ 0`. There is
`a' ∈ A♭` such that every valuation `v ≤ 1` on `A` continuous for the `p`-adic topology (for
every `b` with `v b ≠ 0` some `n` has `v (p ^ n * c) < v b` for all `c`) satisfies
`v(a - a'♯) ≤ v(p) · max(v(a'♯), v(p) ^ m)`. -/
theorem exists_valuation_sub_untilt_le (a : A) (m : ℕ) :
    ∃ a' : PreTilt A p, ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation A Γ₀), (∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) →
        (∀ x, v x ≤ 1) → v (a - a'.untilt) ≤ v p * max (v a'.untilt) (v p ^ m) := by
  obtain ⟨z, rfl, hz⟩ := exists_fontaineTheta_eq_forall_le (p := p) (A := A) a m
  obtain ⟨s, hzs, hs⟩ := exists_eq_teichmuller_add_natCast_mul z
  refine ⟨z.teichmullerCoeff 0, fun Γ₀ _ v hv hle ↦ ?_⟩
  -- `a - a'♯ = p θ(s)`, and the Teichmüller coordinates of `s` are those of `z`, shifted
  have hθz := congrArg (fontaineTheta A p) hzs
  simp only [map_add, map_mul, map_natCast, fontaineTheta_teichmuller] at hθz
  rw [hθz, add_sub_cancel_left, map_mul]
  refine mul_le_mul_right (Valuation.map_fontaineTheta_le hv fun n ↦ ?_) _
  simpa only [Valuation.preTilt_apply, hs] using hz Γ₀ v hv hle (n + 1)

/-- **The integral approximation lemma** (Česnavičius–Scholze, Lemma 2.3.1). Let `A` be integral
perfectoid with the `ϖ`-adic topology, where `ϖ ^ p ∣ p`, and let `a ∈ A` and `m ≥ 0`. There is
`a' ∈ A♭` such that every continuous valuation `v ≤ 1` on `A` satisfies
`v(a - a'♯) ≤ v(p) · max(v(a'♯), v(ϖ) ^ (p m))`. -/
theorem exists_approximation [TopologicalSpace A] {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    (hadic : IsAdic (span {ϖ})) (a : A) (m : ℕ) :
    ∃ a' : PreTilt A p, ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation A Γ₀), v.IsContinuous → (∀ x, v x ≤ 1) →
        v (a - a'.untilt) ≤ v p * max (v a'.untilt) (v ϖ ^ (p * m)) := by
  obtain ⟨a', ha'⟩ := exists_valuation_sub_untilt_le (p := p) a m
  refine ⟨a', fun Γ₀ _ v hvc hle ↦ (ha' Γ₀ v (fun b hb ↦ hvc.exists_pow_mul_lt hadic
    (mem_span_singleton.mpr ((dvd_pow_self ϖ hp.out.ne_zero).trans hϖ)) hb) hle).trans ?_⟩
  -- `v(p) ≤ v(ϖ) ^ p`, as `ϖ ^ p ∣ p` and `v ≤ 1`
  obtain ⟨c, hc⟩ := hϖ
  refine mul_le_mul_right (max_le_max le_rfl ?_) _
  rw [pow_mul]
  refine pow_le_pow_left' ?_ m
  rw [hc, map_mul, map_pow]
  exact mul_le_of_le_one_right' (hle c)

end TauCeti.Perfectoid.IsIntegralPerfectoid
