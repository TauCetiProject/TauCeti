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

* `PreTilt.untilt_add_sModEq`: `(x + y)♯` is congruent modulo `p ^ (n + 1)` to the `p ^ n`-th
  power of the sum of the sharps of the `p ^ n`-th roots of `x` and `y`.
* `Valuation.preTilt_apply`: `v.preTilt hv x = v x♯`.
* `Valuation.preTilt_le_one`, `Valuation.preTilt_eq_of_associated`: if `v ≤ 1`, then `v♭ ≤ 1`,
  and `v♭ t = v ϖ` whenever `t♯` is associated to `ϖ`.
* `Valuation.isContinuous_preTilt`: if `v` is continuous for an `I`-adic topology on `A` and
  `t♯ ∈ I`, then `v♭` is continuous for the `t`-adic topology on `A♭`.
* `Valuation.preTilt_comap`: tilting commutes with pulling back along ring homomorphisms.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, proof of Lemma 2.3.1 and footnote 10.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, proof of Theorem 6.3.
-/

public section

open Ideal

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- The sharp of a sum is congruent modulo `p ^ (n + 1)` to the `p ^ n`-th power of the sum of
the sharps of the `p ^ n`-th roots of the summands: `(x + y)♯` is the `p`-adic limit of these
powers. -/
theorem untilt_add_sModEq (x y : PreTilt A p) (n : ℕ) :
    (x + y).untilt ≡ (((frobeniusEquiv (PreTilt A p) p).symm^[n] x).untilt +
      ((frobeniusEquiv (PreTilt A p) p).symm^[n] y).untilt) ^ p ^ n
      [SMOD span {(p : A)} ^ (n + 1)] := by
  -- `x ↦ x♯` is the Teichmüller map of `A ⧸ p`, and the right side lifts the `n`-th coordinate
  rw [← teichmuller₀_equivPerfection]
  refine Perfection.teichmuller₀_sModEq ?_
  rw [coeff_equivPerfection, map_add, map_add, coeff_eq_mk_untilt_iterate,
    coeff_eq_mk_untilt_iterate]

end PreTilt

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
  hle _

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

end Valuation
