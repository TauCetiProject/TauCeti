/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual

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
* `TauCeti.KashiwaraCrystal.wt_eq_reflection_of_iterate_f_eq_some`,
  `TauCeti.KashiwaraCrystal.wt_eq_reflection_of_iterate_e_eq_some`: the ends of an `i`-string have
  weights exchanged by `sᵢ`.
* `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_f_eq_some`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_e_eq_some`: in a
  seminormal crystal with all weights in `λ - Q₊`, the lower and upper ends of the strings through
  an element of weight in the Weyl orbit of `λ` have weight in this orbit.

## References

* M. Kashiwara, *Crystal bases of modified quantized enveloping algebra*, Duke Math. J. 73 (1994),
  §7 (the Weyl group action on a crystal).
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {B : Type*}
  {c : KashiwaraCrystal D B}

/-- If `εᵢ x = 0` and `φᵢ x = p`, and `fᵢᵖ x = y` is defined, then `wt y = sᵢ (wt x)`. -/
theorem wt_eq_reflection_of_iterate_f_eq_some {i : ι} {x y : B} {p : ℕ} (hε : c.ε i x = 0)
    (hφ : c.φ i x = p) (h : Option.iterate (c.f i) p x = some y) :
    c.wt y = D.reflection i (c.wt x) := by
  have hp : D.pairing (c.wt x) (D.coroot i) = p := by
    have := c.φ_eq_ε_add i x
    rw [hε, hφ, zero_add] at this
    exact_mod_cast this.symm
  rw [CartanDatum.reflection_apply, hp, natCast_zsmul, c.wt_of_iterate_f_eq_some h]

/-- If `φᵢ x = 0` and `εᵢ x = p`, and `eᵢᵖ x = y` is defined, then `wt y = sᵢ (wt x)`. -/
theorem wt_eq_reflection_of_iterate_e_eq_some {i : ι} {x y : B} {p : ℕ} (hφ : c.φ i x = 0)
    (hε : c.ε i x = p) (h : Option.iterate (c.e i) p x = some y) :
    c.wt y = D.reflection i (c.wt x) := by
  simpa [map_neg] using wt_eq_reflection_of_iterate_f_eq_some (c := c.dual) (i := i) (x := x)
    (y := y) (by simpa using hφ) (by simpa using hε) (by simpa using h)

/-- If `x` is at an end of its `i`-string and `φᵢ x = p`, then `fᵢᵖ x` has the weight of `x` or its
reflection. -/
private theorem wt_eq_or_eq_reflection_of_iterate_f_eq_some {i : ι} {x y : B} {p : ℕ}
    (hx : c.ε i x = 0 ∨ c.φ i x = 0) (hφ : c.φ i x = p) (h : Option.iterate (c.f i) p x = some y) :
    c.wt y = c.wt x ∨ c.wt y = D.reflection i (c.wt x) := by
  rcases hx with hx | hx
  · exact Or.inr (wt_eq_reflection_of_iterate_f_eq_some hx hφ h)
  · obtain rfl : p = 0 := by exact_mod_cast hφ.symm.trans hx
    obtain rfl : x = y := by simpa using h
    exact Or.inl rfl

/-- If `x` is at an end of its `i`-string and `εᵢ x = p`, then `eᵢᵖ x` has the weight of `x` or its
reflection. -/
private theorem wt_eq_or_eq_reflection_of_iterate_e_eq_some {i : ι} {x y : B} {p : ℕ}
    (hx : c.ε i x = 0 ∨ c.φ i x = 0) (hε : c.ε i x = p) (h : Option.iterate (c.e i) p x = some y) :
    c.wt y = c.wt x ∨ c.wt y = D.reflection i (c.wt x) := by
  simpa [map_neg] using wt_eq_or_eq_reflection_of_iterate_f_eq_some (c := c.dual) (i := i) (x := x)
    (y := y) (by simpa using hx.symm) (by simpa using hε) (by simpa using h)

/-- The Weyl orbit of `λ` contains the reflections of its elements. -/
private theorem exists_eq_weightAction_of_eq_or_eq_reflection [DecidableEq ι] {lam μ ν : X} {i : ι}
    (hμ : ∃ w : D.weylGroup, μ = D.weightAction w lam) (h : ν = μ ∨ ν = D.reflection i μ) :
    ∃ w : D.weylGroup, ν = D.weightAction w lam := by
  obtain ⟨w, rfl⟩ := hμ
  rcases h with rfl | rfl
  · exact ⟨w, rfl⟩
  · exact ⟨D.weylCoxeterSystem.simple i * w, by
      rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]⟩

namespace IsSeminormal

variable (hc : c.IsSeminormal)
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
      exact le_add_of_nonneg_left hε
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    exact ⟨y, by rw [c.wt_of_iterate_f_eq_some hy, hn, natCast_zsmul]⟩
  · have h : (Option.iterate (c.e i) n x).isSome := by
      rw [hφ, hn] at hφ₀
      rw [hc.isSome_iterate_e_iff]
      refine WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := -(n : ℤ)))
        (le_of_eq_of_le ?_ hφ₀)
      exact_mod_cast congrArg ((↑) : ℤ → WithBot ℤ) (add_neg_cancel (n : ℤ))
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
    (hle : ∀ y, lam - c.wt y ∈ AddSubmonoid.closure (Set.range D.root)) {w : D.weylGroup}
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
  have hneg : -D.weightAction w⁻¹ (D.root i) ∈ AddSubmonoid.closure (Set.range D.root) := by
    simpa [hy'] using hle y'
  have hpos : D.weightAction w⁻¹ (D.root i) ∈ AddSubmonoid.closure (Set.range D.root) := by
    simpa [hz'] using hle z'
  exact D.linearIndependent_root.ne_zero i
    ((LinearEquiv.map_eq_zero_iff _).1 (D.eq_zero_of_mem_closure_of_neg_mem hpos hneg))

/-- In a seminormal crystal all of whose weights lie in `λ - Q₊`, let the weight of `x` be in the
Weyl orbit of `λ`. If `φᵢ x = p` and `fᵢᵖ x = y`, then the weight of `y` is in the Weyl orbit of
`λ`. -/
theorem exists_wt_eq_weightAction_of_iterate_f_eq_some {lam : X}
    (hle : ∀ y, lam - c.wt y ∈ AddSubmonoid.closure (Set.range D.root)) {i : ι} {x y : B}
    (hx : ∃ w : D.weylGroup, c.wt x = D.weightAction w lam) {p : ℕ} (hφ : c.φ i x = p)
    (h : Option.iterate (c.f i) p x = some y) :
    ∃ w : D.weylGroup, c.wt y = D.weightAction w lam := by
  obtain ⟨_, hw⟩ := id hx
  exact exists_eq_weightAction_of_eq_or_eq_reflection hx
    (wt_eq_or_eq_reflection_of_iterate_f_eq_some (hc.ε_eq_zero_or_φ_eq_zero hle hw i) hφ h)

/-- In a seminormal crystal all of whose weights lie in `λ - Q₊`, let the weight of `x` be in the
Weyl orbit of `λ`. If `εᵢ x = p` and `eᵢᵖ x = y`, then the weight of `y` is in the Weyl orbit of
`λ`. -/
theorem exists_wt_eq_weightAction_of_iterate_e_eq_some {lam : X}
    (hle : ∀ y, lam - c.wt y ∈ AddSubmonoid.closure (Set.range D.root)) {i : ι} {x y : B}
    (hx : ∃ w : D.weylGroup, c.wt x = D.weightAction w lam) {p : ℕ} (hε : c.ε i x = p)
    (h : Option.iterate (c.e i) p x = some y) :
    ∃ w : D.weylGroup, c.wt y = D.weightAction w lam := by
  obtain ⟨_, hw⟩ := id hx
  exact exists_eq_weightAction_of_eq_or_eq_reflection hx
    (wt_eq_or_eq_reflection_of_iterate_e_eq_some (hc.ε_eq_zero_or_φ_eq_zero hle hw i) hε h)

end IsSeminormal

end KashiwaraCrystal

end TauCeti
