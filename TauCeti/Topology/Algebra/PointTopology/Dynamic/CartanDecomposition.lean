/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.BigCell
import TauCeti.Topology.Algebra.PointTopology.Dynamic
import TauCeti.Topology.Algebra.PointTopology.Dynamic.BigCell

/-!
# Cartan decompositions with compact sets from a semi-invariant function

Let `G` be a smooth affine group over a ring `R` whose coordinate ring is a domain, let `λ` be a
cocharacter of `G` with a separating parabolic semi-invariant function `f`, and let `E` be a
topological field over `R` with a continuous multiplicative absolute value, such as a local field.
Suppose that there is a compact subset `C` of `G(E)` with `G(E) = C P(λ)(E) = P(-λ)(E) C`. This file
proves that `G(E) = D Z(λ)(E) D` for a compact set `D`, where the factor in `Z(λ)(E)` can moreover
be chosen positive for a given compact open subgroup `K`: conjugation by it maps `K ∩ U(λ)(E)` into
itself, and conjugation by its inverse maps `K ∩ U(-λ)(E)` into itself.

## Outline of the proof

The function `f` is nonzero exactly on the big cell `U(-λ) Z(λ) U(λ)`, and
`f(q g p) = f(q) f(g) f(p)` for `q ∈ P(-λ)(E)` and `p ∈ P(λ)(E)`. Given `g`, let `x, y ∈ C` be such
that `|f(x g y)|` is maximal. Write `h x = q c` and `y h' = c' p` with `c, c' ∈ C`. If `h` and `h'`
vary in a compact set, so do `q` and `p`, and it follows that `|f(h x g y h')| ≤ M |f(x g y)|` for a
constant `M` that does not depend on `g`.

In particular `f(x g y) ≠ 0`, so `x g y = w z u` with `w ∈ U(-λ)(E)`, `z ∈ Z(λ)(E)` and
`u ∈ U(λ)(E)`. For `c ∈ C` one has `f(x g y c⁻¹) = f(z) f(u c⁻¹)` and `f(x g y) = f(z)`, so the
values of `f` on `u C⁻¹` are bounded by `M`. Write `u = q c` with `q ∈ P(-λ)(E)` and `c ∈ C`. Then
`f(q) f(c) = f(u) = 1` and `|f(q)| ≤ M`, so `|f(c)| ≥ M⁻¹`. Thus `c = q⁻¹ u` lies in a compact
subset of the big cell, and its factor `u` lies in a compact set. Similarly `w` lies in a compact
set. This gives the decomposition.

The same argument for `z⁻¹ n z` instead of `u`, where `n` varies in a compact subset `N₀` of
`U(λ)(E)`, uses `f(z) f(z⁻¹ n z c⁻¹) = f(n z c⁻¹)` and `z = w⁻¹ (x g y) u⁻¹`. It shows that
`z⁻¹ N₀ z` lies in a compact set that does not depend on `g`, and similarly for `z N₀' z⁻¹` with
`N₀' ⊆ U(-λ)(E)`. Let `N₀ = K ∩ U(λ)(E)` and `N₀' = K ∩ U(-λ)(E)`. As `λ(t)` contracts compact
subsets of `U(λ)(E)` uniformly for `t → 0`, the element `z⁻¹ λ(t)` is positive for one fixed `t`.
This proves the claim for `g⁻¹`.

## Main results

In the namespace `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant`:

* `exists_isCompact_forall_exists_mul_mul_eq`:
  the decomposition `g = a z b`, with the bounds on `z⁻¹ N₀ z` and `z N₀' z⁻¹`.
* `exists_isCompact_mul_positiveSubmonoid_mul_eq_univ`:
  the decomposition with positive elements of `Z(λ)(E)`.

For nonarchimedean local fields and parabolic subgroups `P(λ)` and `P(-λ)` the hypotheses are
verified in `TauCeti.Algebra.AlgebraicGroup.Parabolic.CartanDecomposition`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4,
  for the Cartan decomposition of a reductive group.
-/

public section

open Filter Set TauCeti TauCeti.Cocharacter TauCeti.PointTopology Topology WithConv
open scoped NNReal Pointwise

universe u

namespace TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant

variable {R H E : Type u} [CommRing R] [CommRing H] [IsDomain H] [HopfAlgebra R H]
  [Algebra.Smooth R H] [Field E] [Algebra R E] [TopologicalSpace E] [IsTopologicalRing E]
  {l : H →ₐc[R] LaurentPolynomial R} {f : H} {v : E →*₀ ℝ≥0}
  {C : Set (WithConv (H →ₐ[R] E))}

/-- Let `C` be compact with `G(E) = C P(λ)(E) = P(-λ)(E) C`. For every `g` the function
`(x, y) ↦ |f(x g y)|` on `C × C` has a maximum, which is not zero. -/
private theorem exists_forall_apply_mul_mul_le (hf : IsSeparatingParabolicSemiInvariant l f)
    (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ)
    (g : WithConv (H →ₐ[R] E)) :
    ∃ x ∈ C, ∃ y ∈ C, (x * g * y).ofConv f ≠ 0 ∧
      ∀ x' ∈ C, ∀ y' ∈ C, v ((x' * g * y').ofConv f) ≤ v ((x * g * y).ofConv f) := by
  obtain ⟨q, hq, x₁, hx₁, h₁⟩ := hPC.ge (mem_univ g⁻¹)
  obtain ⟨y₁, hy₁, p, hp, h₂⟩ := hCP.ge (mem_univ 1)
  have hcont : Continuous fun z : WithConv (H →ₐ[R] E) × WithConv (H →ₐ[R] E) ↦
      v ((z.1 * g * z.2).ofConv f) :=
    hv.comp ((continuous_eval_ofConv f).comp
      ((continuous_fst.mul continuous_const).mul continuous_snd))
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hC.prod hC).exists_isMaxOn ⟨(x₁, y₁), hx₁, hy₁⟩ hcont.continuousOn
  have hmax' (x' : _) (hx' : x' ∈ C) (y' : _) (hy' : y' ∈ C) :
      v ((x' * g * y').ofConv f) ≤ v ((x * g * y).ofConv f) :=
    isMaxOn_iff.1 hmax (x', y') (Set.mk_mem_prod hx' hy')
  refine ⟨x, hxy.1, y, hxy.2, fun h0 ↦ ?_, hmax'⟩
  have h3 := hmax' x₁ hx₁ y₁ hy₁
  rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h3
  beta_reduce at h₁ h₂
  have h4 : q * (x₁ * g * y₁ * p) = 1 := by
    calc _ = q * x₁ * g * (y₁ * p) := by group
      _ = 1 := by rw [h₁, h₂, mul_one, inv_mul_cancel]
  have h5 := congrArg (fun z : WithConv (H →ₐ[R] E) ↦ z.ofConv f) h4
  simp only [hf.apply_mul_of_left_mem_parabolic_oppositeCocharacter hq,
    hf.apply_mul_of_mem_parabolic _ hp, h3, zero_mul, mul_zero, hf.apply_one, zero_ne_one] at h5

/-- Let `C` be compact with `G(E) = C P(λ)(E) = P(-λ)(E) C`, and let `D` be compact. There is a
constant `M` such that, if `|f(x g y)|` is maximal among the values at points `x, y` of `C`, then
`|f(h x g y h')| ≤ M |f(x g y)|` for all `h, h'` in `D`. -/
private theorem exists_forall_apply_mul_mul_le_mul (hf : IsSeparatingParabolicSemiInvariant l f)
    (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ)
    {D : Set (WithConv (H →ₐ[R] E))} (hD : IsCompact D) :
    ∃ M > 0, ∀ g, ∀ x ∈ C, ∀ y ∈ C,
      (∀ x' ∈ C, ∀ y' ∈ C, v ((x' * g * y').ofConv f) ≤ v ((x * g * y).ofConv f)) →
      ∀ h ∈ D, ∀ h' ∈ D, v ((h * (x * g * y) * h').ofConv f) ≤ M * v ((x * g * y).ofConv f) := by
  obtain ⟨M, hM⟩ := (((hD.mul hC).mul hC.inv).union ((hC.inv.mul hC).mul hD)).bddAbove_image
    (hv.comp (continuous_eval_ofConv f)).continuousOn
  refine ⟨max M 1 * max M 1, by positivity, fun g x hx y hy hxy h hh h' hh' ↦ ?_⟩
  obtain ⟨q, hq, c, hc, hqc⟩ := hPC.ge (mem_univ (h * x))
  obtain ⟨c', hc', p, hp, hcp⟩ := hCP.ge (mem_univ (y * h'))
  have hqM : v (q.ofConv f) ≤ max M 1 := (hM (mem_image_of_mem _ (Or.inl
    ⟨_, mul_mem_mul hh hx, _, inv_mem_inv.2 hc, mul_inv_eq_of_eq_mul hqc.symm⟩))).trans
      (le_max_left _ _)
  have hpM : v (p.ofConv f) ≤ max M 1 := (hM (mem_image_of_mem _ (Or.inr
    ⟨_, mul_mem_mul (inv_mem_inv.2 hc') hy, _, hh', by
      simp only [mul_assoc]; exact inv_mul_eq_of_eq_mul hcp.symm⟩))).trans (le_max_left _ _)
  have key : h * (x * g * y) * h' = q * (c * g * c' * p) := by
    calc _ = h * x * g * (y * h') := by group
      _ = _ := by rw [← hqc, ← hcp]; group
  rw [key, hf.apply_mul_of_left_mem_parabolic_oppositeCocharacter hq,
    hf.apply_mul_of_mem_parabolic _ hp, map_mul, map_mul, mul_comm (v ((c * g * c').ofConv f)),
    ← mul_assoc]
  exact mul_le_mul (mul_le_mul hqM hpM zero_le (by positivity)) (hxy c hc c' hc')
    zero_le (by positivity)

variable [IsOpenUnits E]

/-- Let `C` be compact with `G(E) = P(-λ)(E) C`. The points `u` of `U(λ)(E)` for which the values of
`f` on `u C⁻¹` are bounded by `M` form a relatively compact set. -/
private theorem exists_isCompact_subset_unipotent (hf : IsSeparatingParabolicSemiInvariant l f)
    (hv : Continuous v) (hC : IsCompact C)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ)
    {M : ℝ≥0} (hM : 0 < M) :
    ∃ N ⊆ (unipotent E l : Set (WithConv (H →ₐ[R] E))), IsCompact N ∧
      ∀ u ∈ unipotent E l, (∀ c ∈ C, v ((u * c⁻¹).ofConv f) ≤ M) → u ∈ N := by
  have hS : IsCompact (C ∩ {c | M⁻¹ ≤ v (c.ofConv f)}) :=
    hC.inter_right (isClosed_le continuous_const (hv.comp (continuous_eval_ofConv f)))
  obtain ⟨N, hNl, hN, h⟩ := l.exists_isCompact_subset_unipotent_forall_mem hS.inv <| by
    rintro c ⟨-, hc⟩
    obtain ⟨w, hw, p, hp, hwp⟩ := hf.apply_ne_zero_iff.1 <|
      (map_ne_zero v).1 ((inv_pos.2 hM).trans_le hc).ne'
    obtain ⟨u, hu, z, hz, huz⟩ := exists_mem_unipotent_mem_levi (inv_mem hp)
    refine ⟨u, hu, z * w⁻¹, mul_mem (levi_le_parabolic (by rwa [levi_oppositeCocharacter]))
      (inv_mem (unipotent_le_parabolic hw)), ?_⟩
    beta_reduce
    rw [← mul_assoc, ← huz, ← mul_inv_rev, hwp, inv_inv]
  refine ⟨N⁻¹, fun u hu ↦ inv_mem_iff.1 (hNl hu), hN.inv, fun u hu huM ↦ ?_⟩
  obtain ⟨q, hq, c, hc, rfl⟩ := hPC.ge (mem_univ u)
  have h1 : v (q.ofConv f) * v (c.ofConv f) = 1 := by
    rw [← map_mul, ← hf.apply_mul_of_left_mem_parabolic_oppositeCocharacter hq,
      hf.apply_eq_one_of_mem_unipotent hu, map_one]
  refine h _ (inv_mem hu) q hq ?_
  rw [mul_inv_rev, inv_mul_cancel_right, Set.inv_mem_inv]
  refine ⟨hc, (inv_le_iff_one_le_mul₀' hM).2 (h1.ge.trans ?_)⟩
  have h2 := huM c hc
  rw [mul_inv_cancel_right] at h2
  exact mul_le_mul_of_nonneg_right h2 zero_le

/-- Let `C` be compact with `G(E) = C P(λ)(E)`. The points `w` of `U(-λ)(E)` for which the values of
`f` on `C⁻¹ w` are bounded by `M` form a relatively compact set. -/
private theorem exists_isCompact_subset_unipotent_oppositeCocharacter
    (hf : IsSeparatingParabolicSemiInvariant l f) (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ) {M : ℝ≥0} (hM : 0 < M) :
    ∃ N ⊆ (unipotent E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))), IsCompact N ∧
      ∀ w ∈ unipotent E l.oppositeCocharacter,
        (∀ c ∈ C, v ((c⁻¹ * w).ofConv f) ≤ M) → w ∈ N := by
  have hS : IsCompact (C ∩ {c | M⁻¹ ≤ v (c.ofConv f)}) :=
    hC.inter_right (isClosed_le continuous_const (hv.comp (continuous_eval_ofConv f)))
  obtain ⟨N, hNl, hN, h⟩ := l.oppositeCocharacter.exists_isCompact_subset_unipotent_forall_mem hS <|
    by
    rintro c ⟨-, hc⟩
    rw [BialgHom.oppositeCocharacter_oppositeCocharacter]
    exact hf.apply_ne_zero_iff.1 ((map_ne_zero v).1 ((inv_pos.2 hM).trans_le hc).ne')
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at h
  refine ⟨N, hNl, hN, fun w hw hwM ↦ ?_⟩
  obtain ⟨c, hc, p, hp, rfl⟩ := hCP.ge (mem_univ w)
  have h1 : v (c.ofConv f) * v (p.ofConv f) = 1 := by
    rw [← map_mul, ← hf.apply_mul_of_mem_parabolic _ hp,
      hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter hw, map_one]
  refine h _ hw p⁻¹ (inv_mem hp) ?_
  rw [mul_inv_cancel_right]
  refine ⟨hc, (inv_le_iff_one_le_mul₀ hM).2 (h1.ge.trans ?_)⟩
  have h2 := hwM c hc
  rw [inv_mul_cancel_left] at h2
  exact mul_le_mul_of_nonneg_left h2 zero_le

/-- Let `C` be compact with `G(E) = C P(λ)(E) = P(-λ)(E) C`. If `|f(x g y)|` is maximal among the
values at points `x, y` of `C`, then `x g y = w z u` with `w ∈ U(-λ)(E)`, `z ∈ Z(λ)(E)` and
`u ∈ U(λ)(E)`, where `w` and `u` lie in compact sets that do not depend on `g`. -/
private theorem exists_isCompact_forall_exists_mul_mul_eq_mul_mul
    (hf : IsSeparatingParabolicSemiInvariant l f) (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ) :
    ∃ N N' : Set (WithConv (H →ₐ[R] E)), IsCompact N ∧ IsCompact N' ∧ ∀ g, ∃ x ∈ C, ∃ y ∈ C,
      (∀ x' ∈ C, ∀ y' ∈ C, v ((x' * g * y').ofConv f) ≤ v ((x * g * y).ofConv f)) ∧
      ∃ w ∈ N', ∃ z ∈ levi E l, ∃ u ∈ N, w * z * u = x * g * y ∧
        (x * g * y).ofConv f = z.ofConv f := by
  obtain ⟨M, hM, h⟩ := hf.exists_forall_apply_mul_mul_le_mul hv hC hCP hPC
    (hC.inv.union (isCompact_singleton (x := 1)))
  obtain ⟨N, -, hN, hNM⟩ := hf.exists_isCompact_subset_unipotent hv hC hPC hM
  obtain ⟨N', -, hN', hN'M⟩ :=
    hf.exists_isCompact_subset_unipotent_oppositeCocharacter hv hC hCP hM
  refine ⟨N, N', hN, hN', fun g ↦ ?_⟩
  obtain ⟨x, hx, y, hy, h0, hxy⟩ := hf.exists_forall_apply_mul_mul_le hv hC hCP hPC g
  replace h := h g x hx y hy hxy
  obtain ⟨w, hw, p, hp, hwp⟩ := hf.apply_ne_zero_iff.1 h0
  obtain ⟨z, hz, u, hu, rfl⟩ : ∃ z ∈ levi E l, ∃ u ∈ unipotent E l, z * u = p :=
    ⟨_, limit_mem_levi ⟨p, hp⟩, _, limit_inv_mul_mem_unipotent hp, mul_inv_cancel_left _ _⟩
  rw [← mul_assoc] at hwp
  have hwz : (w * z).ofConv f = z.ofConv f := by
    rw [hf.apply_mul_of_mem_parabolic _ (levi_le_parabolic hz),
      hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter hw, one_mul]
  have hzu : (z * u).ofConv f = z.ofConv f := by
    rw [hf.apply_mul_of_mem_parabolic _ (unipotent_le_parabolic hu),
      hf.apply_eq_one_of_mem_unipotent hu, mul_one]
  have hfz : (x * g * y).ofConv f = z.ofConv f := by
    rw [← hwp, hf.apply_mul_of_mem_parabolic _ (unipotent_le_parabolic hu),
      hf.apply_eq_one_of_mem_unipotent hu, mul_one, hwz]
  have hvz : 0 < v (z.ofConv f) := pos_iff_ne_zero.2 ((map_ne_zero v).2 (hfz ▸ h0))
  have hwz' : w * z ∈ parabolic E l.oppositeCocharacter := mul_mem (unipotent_le_parabolic hw)
    (levi_le_parabolic (by rwa [levi_oppositeCocharacter]))
  rw [hfz] at h
  refine ⟨x, hx, y, hy, hxy, w, hN'M w hw fun c hc ↦ le_of_mul_le_mul_right ?_ hvz, z, hz, u,
    hNM u hu fun c hc ↦ le_of_mul_le_mul_right ?_ hvz, hwp, hfz⟩
  · rw [← hzu, ← map_mul, ← hf.apply_mul_of_mem_parabolic _ hp, hzu]
    simpa [← hwp, mul_assoc] using h c⁻¹ (.inl (Set.inv_mem_inv.2 hc)) 1 (.inr rfl)
  · rw [mul_comm, ← hwz, ← map_mul,
      ← hf.apply_mul_of_left_mem_parabolic_oppositeCocharacter hwz', hwz]
    simpa [← hwp, mul_assoc] using h 1 (.inr rfl) c⁻¹ (.inl (Set.inv_mem_inv.2 hc))

/-- **Cartan decomposition with compact sets, and bounds on the conjugates.** Let `v` be a
continuous multiplicative absolute value of `E`, let `C` be compact with
`G(E) = C P(λ)(E) = P(-λ)(E) C`, and let `N₀` and `N₀'` be compact subsets of `U(λ)(E)` and of
`U(-λ)(E)`. There are compact sets `D`, `N₁ ⊆ U(λ)(E)` and `N₁' ⊆ U(-λ)(E)` such that every `g` is a
product `a z b` with `a, b ∈ D` and `z ∈ Z(λ)(E)` for which `z⁻¹ N₀ z ⊆ N₁` and
`z N₀' z⁻¹ ⊆ N₁'`. -/
theorem exists_isCompact_forall_exists_mul_mul_eq (hf : IsSeparatingParabolicSemiInvariant l f)
    (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ)
    {N₀ N₀' : Set (WithConv (H →ₐ[R] E))} (hN₀ : IsCompact N₀) (hN₀l : N₀ ⊆ unipotent E l)
    (hN₀' : IsCompact N₀') (hN₀'l : N₀' ⊆ unipotent E l.oppositeCocharacter) :
    ∃ D, IsCompact D ∧ ∃ N₁ ⊆ (unipotent E l : Set (WithConv (H →ₐ[R] E))), IsCompact N₁ ∧
      ∃ N₁' ⊆ (unipotent E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))), IsCompact N₁' ∧
        ∀ g, ∃ a ∈ D, ∃ z ∈ levi E l, ∃ b ∈ D, a * z * b = g ∧
          (∀ n ∈ N₀, z⁻¹ * n * z ∈ N₁) ∧ ∀ n ∈ N₀', z * n * z⁻¹ ∈ N₁' := by
  obtain ⟨N, N', hN, hN', h⟩ :=
    hf.exists_isCompact_forall_exists_mul_mul_eq_mul_mul hv hC hCP hPC
  obtain ⟨M, hM, hbound⟩ := hf.exists_forall_apply_mul_mul_le_mul hv hC hCP hPC
    (((hN₀.union hC.inv).mul hN'.inv).union (hN.inv.mul (hC.inv.union hN₀')))
  obtain ⟨N₁, hN₁l, hN₁, hN₁M⟩ := hf.exists_isCompact_subset_unipotent hv hC hPC hM
  obtain ⟨N₁', hN₁'l, hN₁', hN₁'M⟩ :=
    hf.exists_isCompact_subset_unipotent_oppositeCocharacter hv hC hCP hM
  refine ⟨(C⁻¹ * N') ∪ (N * C⁻¹), (hC.inv.mul hN').union (hN.mul hC.inv), N₁, hN₁l, hN₁, N₁',
    hN₁'l, hN₁', fun g ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, w, hw, z, hz, u, hu, hwzu, hfz⟩ := h g
  replace hbound := hbound g x hx y hy hxy
  rw [hfz] at hbound
  have hzl := levi_le_parabolic hz
  have hvz : 0 < v (z.ofConv f) :=
    pos_iff_ne_zero.2 ((map_ne_zero v).2 (hf.isUnit_apply hzl).ne_zero)
  have hz' : z ∈ levi E l.oppositeCocharacter := by rwa [levi_oppositeCocharacter]
  refine ⟨x⁻¹ * w, .inl (mul_mem_mul (Set.inv_mem_inv.2 hx) hw), z, hz, u * y⁻¹,
    .inr (mul_mem_mul hu (Set.inv_mem_inv.2 hy)), ?_, fun n hn ↦ hN₁M _ ?_ fun c hc ↦
      le_of_mul_le_mul_right ?_ hvz, fun n hn ↦ hN₁'M _ ?_ fun c hc ↦
      le_of_mul_le_mul_right ?_ hvz⟩
  · calc x⁻¹ * w * z * (u * y⁻¹) = x⁻¹ * (w * z * u) * y⁻¹ := by group
      _ = g := by rw [hwzu]; group
  · simpa using conj_mem_unipotent (inv_mem hzl) (hN₀l hn)
  · rw [mul_comm, ← map_mul, ← hf.apply_mul_of_left_mem_parabolic_oppositeCocharacter
      (levi_le_parabolic hz')]
    convert hbound (n * w⁻¹) (.inl (mul_mem_mul (.inl hn) (Set.inv_mem_inv.2 hw))) (u⁻¹ * c⁻¹)
      (.inr (mul_mem_mul (Set.inv_mem_inv.2 hu) (.inl (Set.inv_mem_inv.2 hc)))) using 4
    rw [← hwzu]
    group
  · exact conj_mem_unipotent (levi_le_parabolic hz') (hN₀'l hn)
  · rw [← map_mul, ← hf.apply_mul_of_mem_parabolic _ hzl]
    convert hbound (c⁻¹ * w⁻¹) (.inl (mul_mem_mul (.inr (Set.inv_mem_inv.2 hc))
      (Set.inv_mem_inv.2 hw))) (u⁻¹ * n) (.inr (mul_mem_mul (Set.inv_mem_inv.2 hu) (.inr hn)))
      using 4
    rw [← hwzu]
    group

/-- **Cartan decomposition with compact sets and positive elements.** Let `v` be a continuous
multiplicative absolute value of `E`, let `C` be compact with `G(E) = C P(λ)(E) = P(-λ)(E) C`, let
`t` be a topologically nilpotent unit of `E`, and let `K` be a subgroup of `G(E)` that is a
neighbourhood of `1` and meets `U(λ)(E)` and `U(-λ)(E)` in compact sets, for instance a compact open
subgroup. There is a compact set `D` such that every element of `G(E)` is a product `a z b` with
`a, b ∈ D` and an element `z` of `Z(λ)(E)` that is positive for `K`. -/
theorem exists_isCompact_mul_positiveSubmonoid_mul_eq_univ
    (hf : IsSeparatingParabolicSemiInvariant l f) (hv : Continuous v) (hC : IsCompact C)
    (hCP : C * (parabolic E l : Set (WithConv (H →ₐ[R] E))) = univ)
    (hPC : (parabolic E l.oppositeCocharacter : Set (WithConv (H →ₐ[R] E))) * C = univ)
    {t : Eˣ} (ht : Tendsto (fun n : ℕ ↦ (t : E) ^ n) atTop (𝓝 0))
    {K : Subgroup (WithConv (H →ₐ[R] E))} (hK : (K : Set (WithConv (H →ₐ[R] E))) ∈ 𝓝 1)
    (hKl : IsCompact ((K ⊓ unipotent E l : Subgroup _) : Set (WithConv (H →ₐ[R] E))))
    (hKl' : IsCompact
      ((K ⊓ unipotent E l.oppositeCocharacter : Subgroup _) : Set (WithConv (H →ₐ[R] E)))) :
    ∃ D : Set (WithConv (H →ₐ[R] E)), IsCompact D ∧
      D * ((K.positiveSubmonoid (unipotent E l) (unipotent E l.oppositeCocharacter)
        (levi E l).subtype).map (levi E l).subtype : Set (WithConv (H →ₐ[R] E))) * D = univ := by
  obtain ⟨D, hD, N₁, hN₁l, hN₁, N₁', hN₁'l, hN₁', h⟩ :=
    hf.exists_isCompact_forall_exists_mul_mul_eq hv hC hCP hPC hKl (fun _ hn ↦ hn.2) hKl'
      fun _ hn ↦ hn.2
  have ht' : Tendsto (fun n : ℕ ↦ ((t ^ n : Eˣ) : E)) atTop (𝓝 0) := by simpa using ht
  obtain ⟨k, hk, hk'⟩ := ((eventually_forall_mem_pointsHom_conj_mem ht' hN₁ hN₁l hK).and
    (eventually_forall_mem_pointsHom_conj_mem ht' hN₁' hN₁'l hK)).exists
  simp only [pointsHom_oppositeCocharacter, map_inv, inv_inv] at hk'
  set s := pointsHom E l (t ^ k)
  have hs : s ∈ levi E l := pointsHom_mem_levi _
  refine ⟨D⁻¹ ∪ {s⁻¹} * D⁻¹, hD.inv.union (isCompact_singleton.mul hD.inv),
    eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨a, ha, z, hz, b, hb, hg, hzN, hzN'⟩ := h g⁻¹
  have hzs : z⁻¹ * s ∈ levi E l := mul_mem (inv_mem hz) hs
  have hzs' : (z⁻¹ * s)⁻¹ ∈ levi E l.oppositeCocharacter := by
    rw [levi_oppositeCocharacter]
    exact inv_mem hzs
  have hcomm : z⁻¹ * s = s * z⁻¹ := l.commute_pointsHom_of_mem_levi (inv_mem hz) _
  have hpos : (⟨z⁻¹ * s, hzs⟩ : levi E l) ∈ K.positiveSubmonoid (unipotent E l)
      (unipotent E l.oppositeCocharacter) (levi E l).subtype := by
    refine Subgroup.mem_positiveSubmonoid_iff.2
      ⟨fun n hn ↦ ⟨?_, conj_mem_unipotent (levi_le_parabolic hzs) hn.2⟩, fun n hn ↦ ⟨?_, by
        simpa using conj_mem_unipotent (levi_le_parabolic hzs') hn.2⟩⟩
    · simpa [hcomm, mul_assoc] using hk _ (hzN n hn)
    · simpa [mul_assoc] using hk' _ (hzN' n hn)
  refine ⟨_, mul_mem_mul (.inl (Set.inv_mem_inv.2 hb)) ⟨_, hpos, rfl⟩, _,
    .inr (mul_mem_mul rfl (Set.inv_mem_inv.2 ha)), ?_⟩
  rw [← inv_inv g, ← hg]
  simp only [Subgroup.subtype_apply]
  group

end TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant
