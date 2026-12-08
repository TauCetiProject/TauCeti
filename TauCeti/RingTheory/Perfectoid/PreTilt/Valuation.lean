/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Valuation.Continuous.Adic

/-!
# The tilt of a continuous valuation

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt
`A♭ = PreTilt A p` and multiplicative sharp map `x ↦ x♯ = x.untilt`. A valuation `v` on `A`
which is continuous for the `p`-adic topology, in the sense that for every `b` with `v b ≠ 0`
some `n` has `v (p ^ n * c) < v b` for all `c`
(`Valuation.isContinuous_iff_of_isAdic_span_singleton`), pulls back along the sharp map to a
valuation `v♭ = v ∘ ♯` on `A♭` (`Valuation.preTilt`).

The sharp map is multiplicative, so only the ultrametric inequality needs proof. It comes from the
congruence

`(x + y)♯ ≡ ((x ^ (1 / p ^ n))♯ + (y ^ (1 / p ^ n))♯) ^ p ^ n  [mod p ^ (n + 1)]`

(`PreTilt.untilt_add_sModEq`), which holds because the right side is the `p ^ n`-th power of a
lift of the `n`-th coordinate of `x + y`. When `v ((x + y)♯) ≠ 0`, continuity makes the error
term smaller than `v ((x + y)♯)` for large `n`, so `v ((x + y)♯)` is the value of the right side,
which is at most `max (v x♯) (v y♯)`.

No perfectoid hypothesis is needed for the construction. It is used for an integral perfectoid
ring `A`, `ϖ`-adically complete with `ϖ ^ p ∣ p`, carrying the `ϖ`-adic topology, and
`ϖ♭ : A♭` with `(ϖ♭)♯` associated to `ϖ`. A continuous valuation `v` is then `p`-adically
continuous, as `p ∈ (ϖ)` (`Valuation.IsContinuous.exists_pow_mul_lt`). If `v ≤ 1`, it tilts to a
valuation `v♭ ≤ 1` with `v♭ ϖ♭ = v ϖ` that is continuous for the `ϖ♭`-adic topology of `A♭`
(`Valuation.isContinuous_preTilt`), and tilting is natural in `A` (`Valuation.preTilt_comap`).

Mathlib's `PreTilt.val` is a valuation on the tilt of the ring of integers `O` of a field with a
real valuation, defined through the coordinates of `O♭` in `O ⧸ p` and without completeness of `O`.
Here `A` is any `p`-adically complete ring and the value group is arbitrary.

## Main definitions

* `Valuation.preTilt`: the valuation `x ↦ v x♯` on `A♭`, for a `p`-adically continuous
  valuation `v` on `A`.

## Main results

* `Valuation.preTilt_apply`: `v.preTilt hv x = v x♯`.
* `Valuation.preTilt_le_one`, `Valuation.preTilt_eq_of_associated`: if `v ≤ 1`, then `v♭ ≤ 1`,
  and `v♭ t = v ϖ` whenever `t♯` is associated to `ϖ`.
* `Valuation.isContinuous_preTilt`: if `v` is continuous for an `I`-adic topology on `A` and
  `t♯ ∈ I`, then `v♭` is continuous for the `t`-adic topology on `A♭`.
* `Valuation.preTilt_comap`: tilting commutes with pulling back along ring homomorphisms.
* `Valuation.map_natCast_lt_one`: a `p`-adically continuous valuation with nontrivial values has
  `v(p) < 1`.
* `Valuation.map_fontaineTheta_le`: for `v` continuous for the `p`-adic topology, a bound on the
  values of the sharps of the Teichmüller coordinates of `z ∈ W(A♭)` bounds `v(θ z)`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, proof of Lemma 2.3.1 and footnote 10.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of Theorem 6.3.
-/

public section

open Ideal

namespace Valuation

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

/-- The ultrametric inequality for `x ↦ v x♯`, for a valuation `v` continuous for the `p`-adic
topology. -/
private theorem map_untilt_add_le (v : Valuation A Γ₀)
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) (x y : PreTilt A p) :
    v (x + y).untilt ≤ max (v x.untilt) (v y.untilt) := by
  rcases eq_or_ne (v (x + y).untilt) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn⟩ := hv _ h0
  set F := (frobeniusEquiv (PreTilt A p) p).symm
  set s := (F^[n] x).untilt + (F^[n] y).untilt
  -- the error term `(x + y)♯ - s ^ p ^ n` is a multiple of `p ^ (n + 1)`, hence of `p ^ n`
  obtain ⟨c, hc⟩ : (p : A) ^ (n + 1) ∣ (x + y).untilt - s ^ p ^ n := by
    simpa [span_singleton_pow, mem_span_singleton] using
      SModEq.sub_mem.mp (PreTilt.untilt_add_sModEq x y n)
  have hval : v (s ^ p ^ n) = v (x + y).untilt := by
    refine v.map_eq_of_sub_lt ?_
    rw [v.map_sub_swap, hc, pow_succ, mul_assoc]
    exact hn _
  rw [← hval, map_pow, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n,
    ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow y n, map_pow, map_pow, ← max_pow]
  exact pow_le_pow_left' (v.map_add _ _) _

/-- **The tilt of a valuation.** A valuation `v` on a `p`-adically complete ring `A` that is
continuous for the `p`-adic topology (for every `b` with `v b ≠ 0` some `n` has
`v (p ^ n * c) < v b` for all `c`) pulls back along the sharp map to the valuation `x ↦ v x♯` on
the tilt `A♭ = PreTilt A p`. For `v` continuous for an `I`-adic topology with `p ∈ I`, the
hypothesis is `fun _ ↦ hv.exists_pow_mul_lt hI hp` (`Valuation.IsContinuous.exists_pow_mul_lt`). -/
noncomputable def preTilt (v : Valuation A Γ₀)
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) :
    Valuation (PreTilt A p) Γ₀ where
  toFun x := v x.untilt
  map_zero' := by simp [PreTilt.untilt_zero]
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' := map_untilt_add_le v hv

variable {v : Valuation A Γ₀} {hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b}

/-- The tilted valuation is `v` applied to the sharp. -/
@[simp]
theorem preTilt_apply (x : PreTilt A p) : v.preTilt hv x = v x.untilt :=
  (rfl)

/-- If `v ≤ 1` on `A`, then `v♭ ≤ 1` on `A♭`. -/
theorem preTilt_le_one (hle : ∀ a : A, v a ≤ 1) (x : PreTilt A p) : v.preTilt hv x ≤ 1 :=
  (preTilt_apply x).trans_le (hle _)

/-- If `v ≤ 1` on `A` and `t♯` is a unit multiple of `ϖ`, then `v♭ t = v ϖ`. -/
theorem preTilt_eq_of_associated (hle : ∀ a : A, v a ≤ 1) {t : PreTilt A p} {ϖ : A}
    (h : Associated t.untilt ϖ) : v.preTilt hv t = v ϖ := by
  obtain ⟨u, hu⟩ := h
  -- a valuation bounded by `1` takes the value `1` on units
  have hu1 : v u = 1 := le_antisymm (hle _) <| by
    simpa [← map_mul] using mul_le_of_le_one_right' (a := v u) (hle (u⁻¹ : Aˣ))
  rw [preTilt_apply, ← hu, map_mul, hu1, mul_one]

/-- **Continuity of the tilted valuation.** Let `A` carry an `I`-adic topology for which `v` is
continuous, and let `t : A♭` have `t♯ ∈ I`. Then `v♭` is continuous for the `t`-adic topology
of `A♭`. For `A` integral perfectoid with the `ϖ`-adic topology, take `I = (ϖ)` and `t = ϖ♭`. -/
theorem isContinuous_preTilt [TopologicalSpace A] {I : Ideal A} (hI : IsAdic I)
    (hvc : v.IsContinuous) {t : PreTilt A p} (ht : t.untilt ∈ I)
    [TopologicalSpace (PreTilt A p)] (htop : IsAdic (span {t})) :
    (v.preTilt hv).IsContinuous := by
  rw [isContinuous_iff_of_isAdic_span_singleton htop]
  intro b hb
  obtain ⟨n, hn⟩ := hvc.exists_pow_mul_lt hI ht hb
  exact ⟨n, fun c ↦ by simpa using hn c.untilt⟩

/-- **Naturality of tilting.** For a ring homomorphism `f : A →+* B` of `p`-adically complete
rings and a `p`-adically continuous valuation `w` on `B`, tilting the pullback of `w` along `f`
is pulling back the tilt of `w` along `f♭ = PreTilt.map p f`. -/
theorem preTilt_comap {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)]
    [IsAdicComplete (span {(p : B)}) B] (f : A →+* B) (w : Valuation B Γ₀)
    (hw : ∀ b : B, w b ≠ 0 → ∃ n : ℕ, ∀ c : B, w ((p : B) ^ n * c) < w b)
    (hwf : ∀ b : A, w.comap f b ≠ 0 → ∃ n : ℕ, ∀ c : A, w.comap f ((p : A) ^ n * c) < w.comap f b) :
    (w.comap f).preTilt hwf = (w.preTilt hw).comap (PreTilt.map p f) := by
  ext x
  simp

omit [Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- A valuation with nontrivial values that is continuous for the `p`-adic topology takes a value
smaller than `1` at `p`. -/
theorem map_natCast_lt_one [Nontrivial Γ₀]
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) : v p < 1 := by
  obtain ⟨n, hn⟩ := hv 1 (by simp)
  have hpn : v p ^ n < 1 := by simpa using hn 1
  by_contra! h
  exact (one_le_pow_of_one_le' h n).not_gt hpn

open WittVector in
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
