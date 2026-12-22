/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
public import TauCeti.Topology.Homotopy.Monodromy.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic

import TauCeti.Analysis.Normed.Module.Connected

/-!
# Lifting a power substitution through a finite covering of a punctured disc

Let `U` be a simply connected, locally path connected space, for instance a polydisc, which is
open and convex. Let `D* = ball 0 R \ {0}` be a punctured disc in `ℂ`, and let `p : E → U × D*` be
a covering map whose fibre over a point has `d` points. Going around the puncture permutes that
fibre, and the permutation has order dividing `d !`. The substitution `t = s ^ n` with `d ! ∣ n`
unwinds it. If `D'* = ball 0 R' \ {0}` with `R' ^ n ≤ R`, the map `(w, s) ↦ (w, s ^ n)` from
`U × D'*` to `U × D*` lifts through `p`, uniquely once the value at one point is fixed. The `d`
points of the fibre therefore extend to `d` lifts that are distinct at every point.

The proof applies the lifting criterion
`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le`. A loop class of `U × D*` is
determined by the degree of the direction of its second coordinate
(`TauCeti.fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective`). The substitution
multiplies that degree by `n` (`Circle.fundamentalGroupMulEquiv_map_pow`), so it sends every loop
class of `U × D'*` to an `n`-th power. Over a fibre with `d` points, the `n`-th power of every loop
class has trivial monodromy (`IsCoveringMap.monodromyPerm_pow_eq_one`), so it lifts to a loop.

This is the topological step of the Puiseux theorem with parameters. Let a monic polynomial in `z`
have analytic coefficients on `U × D` and a discriminant that vanishes only on `U × {0}`. Over
`U × D*` its roots form a covering with `d` sheets, `d` the degree. After the substitution
`t = s ^ n` with `n = d !`, the lifts of the base point are `d` single-valued root functions.

## Main definitions and results

* `TauCeti.powerSubstitution`: the map `(w, s) ↦ (w, s ^ n)` from `U × (ball 0 R' \ {0})` to
  `U × (ball 0 R \ {0})`.
* `IsCoveringMap.existsUnique_continuousMap_lifts_powerSubstitution`: if the fibre over the image
  of `a` has `d` points and `d !` divides `n`, the power substitution has a unique lift through
  the covering map taking a prescribed value at `a`.
* `IsCoveringMap.exists_continuousMap_lifts_powerSubstitution`: the points of that fibre extend to
  lifts of the power substitution which are pairwise distinct at every point.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.33 (the
  lifting criterion) and Proposition 1.34 (uniqueness of lifts).
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, Journal of Symbolic Computation 92 (2019), 52–69, Section 4 (the Puiseux
  theorem with parameters).
-/

public section

noncomputable section

open Function Metric Set

namespace TauCeti

variable (U : Type*) [TopologicalSpace U] {E : Type*} [TopologicalSpace E] {n : ℕ} {R R' : ℝ}

/-- The `n`-th power maps the ball of radius `R'` into that of radius `R` when
`n ≠ 0` and `R' ^ n ≤ R`. -/
theorem mapsTo_pow_ball_zero (hn : n ≠ 0) (hR : R' ^ n ≤ R) :
    MapsTo (fun t : ℂ => t ^ n) (ball 0 R') (ball 0 R) := by
  intro t ht
  rw [mem_ball_zero_iff, norm_pow]
  exact (pow_lt_pow_left₀ (mem_ball_zero_iff.mp ht) (norm_nonneg _) hn).trans_le hR

/-- The `n`-th power maps the punctured ball of radius `R'` into that of radius `R` when
`n ≠ 0` and `R' ^ n ≤ R`. -/
theorem mapsTo_pow_ball_zero_diff_singleton (hn : n ≠ 0) (hR : R' ^ n ≤ R) :
    MapsTo (fun t : ℂ => t ^ n) (ball 0 R' \ {0}) (ball 0 R \ {0}) :=
  fun _ ht => ⟨mapsTo_pow_ball_zero hn hR ht.1, pow_ne_zero n ht.2⟩

/-- The substitution `t ↦ c + t ^ n` maps the ball of radius `R'` about `0` into the ball of
radius `R` about `c` when `n ≠ 0` and `R' ^ n ≤ R`. -/
theorem mapsTo_add_pow_ball {c : ℂ} (hn : n ≠ 0) (hR : R' ^ n ≤ R) :
    MapsTo (fun t : ℂ => c + t ^ n) (ball 0 R') (ball c R) := fun _ ht => by
  simpa [mem_ball_iff_norm] using mapsTo_pow_ball_zero hn hR ht

/-- A power-times-factor form `G b = b.2 ^ m * w b` for `G` off the hyperplane `t = 0`, on
`V × (ball 0 R \ {0})`, pulls back along `(w, t) ↦ (w, t ^ n)` to the form
`G (b.1, b.2 ^ n) = b.2 ^ (n * m) * w (b.1, b.2 ^ n)`, with the factor `w` pulled back along the
same map and exponent `n * m`, in a neighbourhood of every point `(x, 0)` with `x ∈ V`. -/
theorem eventually_comp_pow_eq_pow_mul {V : Set E} {G w : E × ℂ → ℂ} {m : ℕ} (hV : IsOpen V)
    (hR : 0 < R) (hn : n ≠ 0)
    (h : ∀ b ∈ V ×ˢ (ball 0 R \ {0}), G b = b.2 ^ m * w b) {x : E} (hx : x ∈ V) :
    ∀ᶠ b in nhds (x, (0 : ℂ)), b.2 ≠ 0 →
      G (b.1, b.2 ^ n) = b.2 ^ (n * m) * w (b.1, b.2 ^ n) := by
  have hcont : Continuous fun b : E × ℂ ↦ (b.1, b.2 ^ n) := by fun_prop
  have hx' : (fun b : E × ℂ ↦ (b.1, b.2 ^ n)) (x, (0 : ℂ)) ∈ V ×ˢ ball (0 : ℂ) R := by
    rw [mem_prod]
    exact ⟨hx, by simpa [zero_pow hn] using hR⟩
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    ((hV.prod isOpen_ball).mem_nhds hx')] with b hb hb0
  simpa only [← pow_mul] using h _ ⟨hb.1, hb.2, pow_ne_zero n hb0⟩

/-- The **power substitution** `(w, s) ↦ (w, s ^ n)` from `U × (ball 0 R' \ {0})` to
`U × (ball 0 R \ {0})`, for `n ≠ 0` and `R' ^ n ≤ R`. -/
def powerSubstitution (hn : n ≠ 0) (hR : R' ^ n ≤ R) :
    C(U × ↥(ball (0 : ℂ) R' \ {0}), U × ↥(ball (0 : ℂ) R \ {0})) :=
  (ContinuousMap.id U).prodMap
    ⟨fun s => ⟨(s : ℂ) ^ n, mapsTo_pow_ball_zero_diff_singleton hn hR s.property⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

@[simp]
theorem powerSubstitution_apply_fst (hn : n ≠ 0) (hR : R' ^ n ≤ R)
    (a : U × ↥(ball (0 : ℂ) R' \ {0})) : (powerSubstitution U hn hR a).1 = a.1 :=
  (rfl)

@[simp]
theorem coe_powerSubstitution_apply_snd (hn : n ≠ 0) (hR : R' ^ n ≤ R)
    (a : U × ↥(ball (0 : ℂ) R' \ {0})) :
    ((powerSubstitution U hn hR a).2 : ℂ) = (a.2 : ℂ) ^ n :=
  (rfl)

variable {U}

/-- The direction of the second coordinate of the power substitution is the `n`-th power of the
direction of the second coordinate. -/
private theorem directionFrom_comp_snd_comp_powerSubstitution (hn : n ≠ 0) (hR : R' ^ n ≤ R) :
    (((0 : ℂ).directionFrom (ball 0 R)).comp ContinuousMap.snd).comp
        (powerSubstitution U hn hR) =
      (⟨(· ^ n), continuous_pow n⟩ : C(Circle, Circle)).comp
        (((0 : ℂ).directionFrom (ball 0 R')).comp ContinuousMap.snd) := by
  ext a
  simp [div_pow]

/-- **Lifting the power substitution.** Let `p : E → U × (ball 0 R \ {0})` be a covering map, with
`U` simply connected and locally path connected. If the fibre over the image of `a` under the power
substitution `(w, s) ↦ (w, s ^ n)` is finite with `d` points, and `d !` divides `n`, then the power
substitution has a unique continuous lift through `p` taking any prescribed value `e` of that fibre
at `a`. -/
theorem _root_.IsCoveringMap.existsUnique_continuousMap_lifts_powerSubstitution
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {p : E → U × ↥(ball (0 : ℂ) R \ {0})} (hp : IsCoveringMap p) (hn : n ≠ 0) (hR : R' ^ n ≤ R)
    {a : U × ↥(ball (0 : ℂ) R' \ {0})} [Finite (p ⁻¹' {powerSubstitution U hn hR a})]
    (hdvd : (Nat.card (p ⁻¹' {powerSubstitution U hn hR a})).factorial ∣ n) {e : E}
    (he : p e = powerSubstitution U hn hR a) :
    ∃! F : C(U × ↥(ball (0 : ℂ) R' \ {0}), E), F a = e ∧ p ∘ F = powerSubstitution U hn hR := by
  set q := powerSubstitution U hn hR
  have hR' : 0 < R' := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 a.2.property.1)
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) hR')
  have : LocallyPathConnectedSpace ↥(ball (0 : ℂ) R' \ {0}) :=
    (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  refine hp.existsUnique_continuousMap_lifts_of_range_le he ?_
  rintro _ ⟨g, rfl⟩
  -- The degree of the direction of the second coordinate identifies `π₁(U × (ball 0 R \ {0}))`
  -- with `ℤ`, and the power substitution multiplies it by `n`.
  let dA := ((0 : ℂ).directionFrom (ball 0 R')).comp
    (ContinuousMap.snd : C(U × ↥(ball (0 : ℂ) R' \ {0}), _))
  let dX := ((0 : ℂ).directionFrom (ball 0 R)).comp
    (ContinuousMap.snd : C(U × ↥(ball (0 : ℂ) R \ {0}), _))
  let W := (Circle.fundamentalGroupMulEquiv _).toMonoidHom.comp (FundamentalGroup.map dX (q a))
  have hW : Bijective W := fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective (q a)
  let pow : C(Circle, Circle) := ⟨(· ^ n), continuous_pow n⟩
  have hd : dX.comp q = pow.comp dA := directionFrom_comp_snd_comp_powerSubstitution hn hR
  have hWq : W (FundamentalGroup.map q a g) =
      Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.map dA a g) ^ n := by
    have h₁ : W (FundamentalGroup.map q a g) =
        Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.map (dX.comp q) a g) :=
      congrArg (Circle.fundamentalGroupMulEquiv _)
        (CategoryTheory.End.ext (FundamentalGroupoid.map_comp_map dX q g.asHom)).symm
    -- rewriting `dX.comp q` also changes the base point of the circle, so it is done on a
    -- statement whose base point is that of `FundamentalGroup.map (dX.comp q) a`
    have h₂ : Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.map (dX.comp q) a g) =
        Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.map (pow.comp dA) a g) := by
      rw [hd]
    rw [h₁, h₂]
    exact (congrArg _
      (CategoryTheory.End.ext (FundamentalGroupoid.map_comp_map pow dA g.asHom))).trans
      (Circle.fundamentalGroupMulEquiv_map_pow n _)
  -- So the image of `g` is an `n`-th power, which has trivial monodromy.
  obtain ⟨h, hh⟩ := hW.2 (Circle.fundamentalGroupMulEquiv _ (FundamentalGroup.map dA a g))
  have hgh : W (FundamentalGroup.map q a g) = W (h ^ n) := by rw [hWq, map_pow, hh]
  rw [hW.1 hgh]
  refine (hp.monodromy_eq_self_iff_mem_range ⟨e, he⟩ (h ^ n)).1 ?_
  rw [← IsCoveringMap.coe_monodromyPerm, hp.monodromyPerm_pow_eq_one hdvd h]
  exact Equiv.Perm.one_apply _

/-- **The points of a fibre extend to pointwise distinct lifts of the power substitution.** Under
the hypotheses of `IsCoveringMap.existsUnique_continuousMap_lifts_powerSubstitution`, each point
`e` of the fibre over the image of `a` is the value at `a` of a lift `F e` of the power
substitution, and at every point `b` the values `F e b` are pairwise distinct. -/
theorem _root_.IsCoveringMap.exists_continuousMap_lifts_powerSubstitution
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {p : E → U × ↥(ball (0 : ℂ) R \ {0})} (hp : IsCoveringMap p) (hn : n ≠ 0) (hR : R' ^ n ≤ R)
    (a : U × ↥(ball (0 : ℂ) R' \ {0})) [Finite (p ⁻¹' {powerSubstitution U hn hR a})]
    (hdvd : (Nat.card (p ⁻¹' {powerSubstitution U hn hR a})).factorial ∣ n) :
    ∃ F : p ⁻¹' {powerSubstitution U hn hR a} → C(U × ↥(ball (0 : ℂ) R' \ {0}), E),
      (∀ e, F e a = e ∧ p ∘ F e = powerSubstitution U hn hR) ∧ ∀ b, Injective fun e ↦ F e b := by
  choose F hF using fun e : p ⁻¹' {powerSubstitution U hn hR a} ↦
    (hp.existsUnique_continuousMap_lifts_powerSubstitution hn hR hdvd e.property).exists
  refine ⟨F, hF, fun b e e' h ↦ Subtype.ext ?_⟩
  have hR' : 0 < R' := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 a.2.property.1)
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) hR')
  -- two lifts agreeing at `b` agree everywhere, in particular at `a`
  rw [← (hF e).1, ← (hF e').1,
    hp.eq_of_comp_eq (F e).continuous (F e').continuous ((hF e).2.trans (hF e').2.symm) b h]

end TauCeti
