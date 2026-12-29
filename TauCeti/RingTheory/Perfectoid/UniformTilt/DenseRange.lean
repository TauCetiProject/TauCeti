/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.MetricCriterion
import TauCeti.RingTheory.Perfectoid.UniformTilt.Approximation

/-!
# Perfectoidness along dense homomorphisms

`RingHom.isPerfectoidTateRing_of_denseRange` gives perfectoidness at a prime `p` for a complete
Hausdorff uniform Tate ring receiving a continuous homomorphism with dense image from a
perfectoid Tate ring at `p`. The chosen lifts of power-bounded elements need not be power bounded.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017, Lemma 2.8.4.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory II*, Theorem 3.3.18(ii).
-/

public section

open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt Topology Filter

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type*}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]

namespace TauCeti.Perfectoid.uniformTilt

variable [IsUniform A] [Fact (IsTopologicallyNilpotent (p : A))]
  [Fact (IsTopologicallyNilpotent (p : B))]

/-- Within a ball of radius r, a second sharp correction with error at most c r also bounds
the combined error by c r when c dominates the gauge of p and c r ≤ r. -/
private theorem gauge_sub_sharp_add_le (ϖ : PseudoUniformizerRoots p A)
    {c r : ℝ} (hc : ϖ.gauge (p : A) ≤ c) (hcr : c * r ≤ r)
    {a : A} {y z : uniformTilt p A} (ha : ϖ.gauge a ≤ r)
    (hy : ϖ.gauge (a - coeff p A 0 y) ≤ r)
    (hz : ϖ.gauge (a - coeff p A 0 y - coeff p A 0 z) ≤ c * r) :
    ϖ.gauge (a - coeff p A 0 (y + z)) ≤ c * r := by
  have sub {u v : A} {d : ℝ} (hu : ϖ.gauge u ≤ d) (hv : ϖ.gauge v ≤ d) :
      ϖ.gauge (u - v) ≤ d := by
    rw [sub_eq_add_neg]
    exact (ϖ.isNonarchimedean_gauge _ _).trans (max_le hu (by rwa [map_neg_eq_map]))
  have h₁ : ϖ.gauge (coeff p A 0 y) ≤ r := by simpa using sub ha hy
  have h₂ : ϖ.gauge (coeff p A 0 z) ≤ r := by simpa using sub hy (hz.trans hcr)
  have he := (gauge_sharp_add_sub_le ϖ y z).trans
    (mul_le_mul hc (max_le h₁ h₂) (le_max_of_le_left (apply_nonneg _ _))
      ((apply_nonneg _ _).trans hc))
  simpa only [sub_sub_sub_cancel_right] using sub hz he

/-- For a continuous homomorphism matching the two parameters, an element bounded by d
with image bounded by r admits a sharp correction with errors at most c d and c r when
c lies between the source gauge of p and one, and c ^ n * d ≤ r. -/
private theorem exists_sharp_two_gauges [IsPerfectoidTateRing p A]
    (ϖ : PseudoUniformizerRoots p A) (ψ : PseudoUniformizerRoots p B)
    (f : A →+* B) (hf : Continuous f) (h : f (ϖ.root 0) = ψ.root 0)
    {c : ℝ} (hc : ϖ.gauge (p : A) ≤ c) (hc' : c ≤ 1) (n : ℕ)
    (a : A) (d r : ℝ) (ha : ϖ.gauge a ≤ d) (hb : ψ.gauge (f a) ≤ r)
    (hr : c ^ n * d ≤ r) :
    ∃ y : uniformTilt p A, ϖ.gauge (a - coeff p A 0 y) ≤ c * d ∧
      ψ.gauge (f (a - coeff p A 0 y)) ≤ c * r := by
  have hc₀ := (apply_nonneg _ _).trans hc
  induction n generalizing a d r with
  | zero =>
    obtain ⟨y, hy, _⟩ := exists_gauge_sub_sharp_le ϖ a
    have he := hy.trans (mul_le_mul hc ha (apply_nonneg _ _) hc₀)
    refine ⟨y, he, (ϖ.gauge_map_le ψ f hf h _).trans (he.trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (by simpa using hr) hc₀
  | succ n ih =>
    have hd := (apply_nonneg _ _).trans ha
    have hr₀ := (apply_nonneg _ _).trans hb
    -- Correct at a larger target radius first, then correct the residual at radius r.
    let s := max r (c ^ n * d)
    have hs : c * s ≤ r := by
      dsimp only [s]
      rw [mul_max_of_nonneg _ _ hc₀]
      exact max_le (mul_le_of_le_one_left hr₀ hc') (by rwa [← mul_assoc, ← pow_succ'])
    obtain ⟨y, hy, hy'⟩ := ih a d s ha (hb.trans (le_max_left _ _)) (le_max_right _ _)
    obtain ⟨z, hz, hz'⟩ := ih _ (c * d) r hy (hy'.trans hs)
      (by rwa [← mul_assoc, ← pow_succ])
    refine ⟨y + z, gauge_sub_sharp_add_le ϖ hc (mul_le_of_le_one_left hd hc') ha
      (hy.trans (mul_le_of_le_one_left hd hc')) (hz.trans ?_), ?_⟩
    · exact mul_le_of_le_one_left ((apply_nonneg _ _).trans hy) hc'
    · have hpB : ψ.gauge (p : B) ≤ c := by
        simpa using (ϖ.gauge_map_le ψ f hf h p).trans hc
      have hyB := hy'.trans hs
      simp only [map_sub] at hyB hz' ⊢
      simpa only [← map_add, coeff_map] using gauge_sub_sharp_add_le ψ hpB
        (mul_le_of_le_one_left hr₀ hc') (y := map f hf y) (z := map f hf z) hb
        (by simpa only [coeff_map] using hyB) (by simpa only [coeff_map] using hz')

end TauCeti.Perfectoid.uniformTilt

/-- At a prime `p`, a complete Hausdorff uniform Tate ring receiving a continuous map with
dense image from a perfectoid Tate ring at `p` is perfectoid at `p`. -/
theorem RingHom.isPerfectoidTateRing_of_denseRange [IsPerfectoidTateRing p A]
    (f : A →+* B) (hf : Continuous f) (hd : DenseRange f) : IsPerfectoidTateRing p B := by
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have hpA := IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p (R := A)
  have : Fact (IsTopologicallyNilpotent (p : A)) := ⟨hpA⟩
  have : Fact (IsTopologicallyNilpotent (p : B)) := ⟨by simpa using hpA.map hf⟩
  obtain ⟨ϖ⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let ψ := ϖ.map f hf
  obtain ⟨c, hc, hc'⟩ := exists_between (ϖ.gauge_lt_one_iff.mpr hpA)
  have hc₀ := (apply_nonneg _ _).trans_lt hc
  apply ψ.isPerfectoidTateRing_of_exists_gauge_sub_pow_le hp.out.one_lt hc'
  intro b
  have hne : {x : B | ψ.gauge ((b : B) - x) < c} ∈ 𝓝 (b : B) := by
    have ht : Tendsto (fun x : B ↦ (b : B) - x) (𝓝 (b : B)) (𝓝 0) := by
      have hcont : Continuous (fun x : B ↦ (b : B) - x) := continuous_const.sub continuous_id
      simpa only [sub_self] using hcont.tendsto (b : B)
    exact ht (ψ.gauge_hasBasis_nhds_zero.mem_of_mem hc₀)
  obtain ⟨a, ha'⟩ := hd.exists_mem_open isOpen_interior ⟨_, mem_interior_iff_mem_nhds.mpr hne⟩
  have ha : ψ.gauge ((b : B) - f a) < c := interior_subset ha'
  have hb : ψ.gauge (f a) ≤ 1 := by
    have h := ψ.isNonarchimedean_gauge (b : B) (-((b : B) - f a))
    rw [← sub_eq_add_neg, sub_sub_cancel, map_neg_eq_map] at h
    exact h.trans (max_le (ψ.gauge_le_one_iff.mpr b.property) (le_trans (le_of_lt ha) hc'.le))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀.le hc').mul_const (ϖ.gauge a)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c ^ n * ϖ.gauge a < 1 :=
    (hlim.eventually (gt_mem_nhds (by simp : (0 : ℝ) * ϖ.gauge a < 1))).exists
  obtain ⟨y, _, hy⟩ := exists_sharp_two_gauges ϖ ψ f hf (by simp [ψ]) hc.le hc'.le
    n a _ 1 le_rfl hb hn.le
  refine ⟨f (coeff p A 1 y), ?_⟩
  have hpow : coeff p A 1 y ^ p = coeff p A 0 y := coeff_pow_p y 0
  rw [← map_pow, hpow]
  rw [mul_one, map_sub] at hy
  simpa only [sub_add_sub_cancel] using
    (ψ.isNonarchimedean_gauge _ _).trans (max_le ha.le hy)
