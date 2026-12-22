/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal
import TauCeti.LinearAlgebra.LinearIndependent.NatSpan

/-!
# The Weyl group and the weights of a seminormal crystal

The set of weights of a seminormal crystal over a Cartan datum is stable under the Weyl group: if
`⟨wt x, hᵢ⟩ = n ≥ 0`, then `fᵢⁿ x` is defined and has weight `sᵢ (wt x)`, and similarly with `eᵢ`
when `⟨wt x, hᵢ⟩ < 0`.

Suppose moreover that every weight of the crystal lies in `λ - Q₊`, where `Q₊` is the set of natural
combinations of the simple roots. Then an element `x` whose weight lies in the Weyl orbit of `λ` is
at an end of each of its strings: `εᵢ x = 0` or `φᵢ x = 0` for every `i`. Indeed, if both were
positive and `wt x = w λ`, then `w λ + αᵢ` and `w λ - αᵢ` would be weights, hence so would be
`λ + w⁻¹αᵢ` and `λ - w⁻¹αᵢ`. Then `-w⁻¹αᵢ` and `w⁻¹αᵢ` would both be in `Q₊`, which is impossible
since the simple roots are linearly independent.

The converse fails: in the crystal of type `A₂` with highest weight `2ω₁ + ω₂` and highest weight
element `b`, the element `f₂ f₂ f₁ b` is at an end of each of its strings, but its weight
`2ω₁ - 2ω₂` is not in the Weyl orbit of `2ω₁ + ω₂`.

## Main results

* `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction`: the weights of a seminormal
  crystal are stable under the Weyl group.
* `TauCeti.KashiwaraCrystal.IsSeminormal.ε_eq_zero_or_φ_eq_zero`: elements of weight in the Weyl
  orbit of the highest weight are at an end of each of their strings.

## References

* M. Kashiwara, *Crystal bases of modified quantized enveloping algebra*, Duke Math. J. 73 (1994),
  §7 (the Weyl group action on a crystal).
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {B : Type*}
  (c : KashiwaraCrystal D B) {i : ι} {n : ℕ} {x y : B}

/-- Lowering `n` times subtracts `n` times the simple root from the weight. -/
theorem wt_of_iterate_f_eq_some (h : Option.iterate (c.f i) n x = some y) :
    c.wt y = c.wt x - n • D.root i := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [ih h, c.wt_of_f_eq_some hz, succ_nsmul']
    abel

/-- Raising `n` times adds `n` times the simple root to the weight. -/
theorem wt_of_iterate_e_eq_some (h : Option.iterate (c.e i) n x = some y) :
    c.wt y = c.wt x + n • D.root i := by
  induction n generalizing x with
  | zero => simp_all
  | succ n ih =>
    rw [Option.iterate_succ, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    rw [ih h, c.wt_of_e_eq_some hz, succ_nsmul']
    abel

namespace IsSeminormal

variable {c} (hc : c.IsSeminormal)
include hc

/-- The weights of a seminormal crystal are stable under the simple reflections. -/
theorem exists_wt_eq_reflection (i : ι) (x : B) : ∃ y, c.wt y = D.reflection i (c.wt x) := by
  have hφ := c.φ_eq_ε_add i x
  have hε := hc.zero_le_ε (i := i) (x := x)
  have hφ₀ := hc.zero_le_φ (i := i) (x := x)
  rw [CartanDatum.reflection_apply]
  obtain ⟨n, hn | hn⟩ := (D.pairing (c.wt x) (D.coroot i)).eq_nat_or_neg
  · have h : (Option.iterate (c.f i) n x).isSome := by
      rw [hc.isSome_iterate_f_iff, hφ, hn]
      revert hε
      induction c.ε i x using WithBot.recBotCoe with
      | bot => simp
      | coe a => norm_cast; omega
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact ⟨y, by rw [c.wt_of_iterate_f_eq_some hy, hn, natCast_zsmul]⟩
  · have h : (Option.iterate (c.e i) n x).isSome := by
      rw [hφ, hn] at hφ₀
      rw [hc.isSome_iterate_e_iff]
      revert hφ₀
      induction c.ε i x using WithBot.recBotCoe with
      | bot => simp
      | coe a => norm_cast; omega
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact ⟨y, by rw [c.wt_of_iterate_e_eq_some hy, hn, neg_smul, natCast_zsmul, sub_neg_eq_add]⟩

variable [DecidableEq ι]

/-- **The weights of a seminormal crystal are stable under the Weyl group.** -/
theorem exists_wt_eq_weightAction (w : D.weylGroup) (x : B) :
    ∃ y, c.wt y = D.weightAction w (c.wt x) := by
  induction w using D.weylCoxeterSystem.simple_induction generalizing x with
  | simple i =>
    simpa only [CartanDatum.weightAction_weylCoxeterSystem_simple] using
      hc.exists_wt_eq_reflection i x
  | one => exact ⟨x, by simp⟩
  | mul u v hu hv =>
    obtain ⟨y, hy⟩ := hv x
    obtain ⟨z, hz⟩ := hu y
    exact ⟨z, by rw [hz, hy, map_mul, mul_apply_eq_comp]⟩

/-- **Elements of extremal weight are at an end of each string.** In a seminormal crystal all of
whose weights lie in `λ - Q₊`, with `Q₊` the natural combinations of the simple roots, an element
whose weight is in the Weyl orbit of `λ` has `εᵢ x = 0` or `φᵢ x = 0` for every `i`. -/
theorem ε_eq_zero_or_φ_eq_zero {lam : X}
    (hle : ∀ y, lam - c.wt y ∈ Submodule.span ℕ (Set.range D.root)) {w : D.weylGroup}
    (hx : c.wt x = D.weightAction w lam) (i : ι) : c.ε i x = 0 ∨ c.φ i x = 0 := by
  rw [← hc.e_eq_none_iff, ← hc.f_eq_none_iff]
  by_contra! h
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain ⟨y', hy'⟩ := hc.exists_wt_eq_weightAction w⁻¹ y
  obtain ⟨z', hz'⟩ := hc.exists_wt_eq_weightAction w⁻¹ z
  have hw : D.weightAction w⁻¹ (D.weightAction w lam) = lam := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [c.wt_of_e_eq_some hy, hx, map_add, hw] at hy'
  rw [c.wt_of_f_eq_some hz, hx, map_sub, hw] at hz'
  have hneg : -D.weightAction w⁻¹ (D.root i) ∈ Submodule.span ℕ (Set.range D.root) := by
    simpa [hy'] using hle y'
  have hpos : D.weightAction w⁻¹ (D.root i) ∈ Submodule.span ℕ (Set.range D.root) := by
    simpa [hz'] using hle z'
  have h0 := (D.linearIndependent_root.restrict_scalars' ℕ).eq_zero_of_mem_natSpan_of_neg_mem
    hpos hneg
  exact D.linearIndependent_root.ne_zero i ((LinearEquiv.map_eq_zero_iff _).1 h0)

end IsSeminormal

end KashiwaraCrystal

end TauCeti
