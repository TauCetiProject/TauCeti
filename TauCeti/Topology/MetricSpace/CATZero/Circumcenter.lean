/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.Length.Minimizer

/-!
# Circumcentres and the Bruhat–Tits fixed point theorem

For a set `S` of a pseudometric space, the *circumradius* of `S` at a point `x` is
`r_S(x) = ⨆ a ∈ S, d(x, a)`, written here as the indexed supremum `⨆ a : S, dist x a` over the
subtype. A *circumcentre* of `S` is a point minimizing `r_S`, that is, the centre of a smallest
closed ball containing `S`. It is not Mathlib's `Affine.Simplex.circumcenter`, the point
equidistant from the vertices of a simplex. Since the real supremum is `0` over an empty or
unbounded family, every statement below assumes `S` nonempty and bounded.

In a CAT(0) space the CN inequality makes `r_S²` midpoint `1`-strongly convex, so circumcentres
satisfy a variance inequality, exist in complete spaces and are unique in metric spaces. A group
acting by isometries and preserving `S` permutes the circumcentres of `S`, so it fixes the unique
one. Applied to an orbit, this is the fixed point theorem of Bruhat and Tits: a group acting by
isometries on a complete CAT(0) metric space with a bounded orbit has a fixed point.

## Main results

* `IsMinOn.iSup_dist_sq_add_dist_sq_le`: the variance inequality `r_S(c)² + d(y, c)² ≤ r_S(y)²`
  at a circumcentre `c` of `S`, in a CAT(0) pseudometric space.
* `IsMinOn.eq_of_iSup_dist_le`: in a CAT(0) metric space, a point whose circumradius is at most
  that of a circumcentre is that circumcentre.
* `TauCeti.exists_circumcenter`: a nonempty bounded set of a complete CAT(0) pseudometric space has
  a circumcentre.
* `TauCeti.existsUnique_circumcenter`: in a complete CAT(0) metric space the circumcentre is unique.
* `IsMinOn.smul_eq_of_forall_smul_mem`: a group acting by isometries on a CAT(0) metric space and
  preserving `S` fixes every circumcentre of `S`.
* `TauCeti.exists_forall_smul_eq_of_isBounded_orbit`: the Bruhat–Tits fixed point theorem.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local. I. Données radicielles valuées*,
  Publ. Math. IHÉS 41 (1972), 5--251; §3.2, Lemme 3.2.3.
* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003), 357--390;
  Prop 1.7.
-/

public section

open Bornology Set

variable {X : Type*} [PseudoMetricSpace X] {S : Set X}

namespace TauCeti

/-- The distances from a point to the points of a bounded set are bounded above. -/
private theorem bddAbove_range_dist (hS : IsBounded S) (x : X) :
    BddAbove (range fun a : S ↦ dist x a) := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall x
  exact ⟨r, by rintro _ ⟨a, rfl⟩; exact Metric.mem_closedBall'.1 (hr a.property)⟩

/-- The circumradius of a nonempty bounded set is `1`-Lipschitz. -/
private theorem lipschitzWith_iSup_dist (hne : S.Nonempty) (hS : IsBounded S) :
    LipschitzWith 1 fun x : X ↦ ⨆ a : S, dist x a := by
  have := hne.to_subtype
  refine LipschitzWith.of_le_add fun x y ↦ ciSup_le fun a ↦ ?_
  linarith [dist_triangle x y a, le_ciSup (bddAbove_range_dist hS y) a]

/-- In a CAT(0) space the square of the circumradius of a nonempty bounded set is midpoint
`1`-strongly convex: this is the CN inequality, taken at each point of the set. -/
private theorem iSup_dist_sq_le_of_dist_eq_half [IsCATZeroSpace X] (hne : S.Nonempty)
    (hS : IsBounded S) {q q' m : X} (h₁ : dist q m = dist q q' / 2)
    (h₂ : dist m q' = dist q q' / 2) :
    (⨆ a : S, dist m a) ^ 2 ≤
      (⨆ a : S, dist q a) ^ 2 / 2 + (⨆ a : S, dist q' a) ^ 2 / 2 -
        1 / 4 * dist q q' ^ 2 := by
  have := hne.to_subtype
  set R := (⨆ a : S, dist q a) ^ 2 / 2 + (⨆ a : S, dist q' a) ^ 2 / 2 -
    1 / 4 * dist q q' ^ 2 with hRdef
  have ha : ∀ a : S, dist m a ^ 2 ≤ R := fun a ↦ by
    have hcn := IsCATZeroSpace.dist_sq_le_of_dist_eq_half h₁ h₂ (a : X)
    rw [dist_comm (a : X) m, dist_comm (a : X) q, dist_comm (a : X) q'] at hcn
    have hq := pow_le_pow_left₀ dist_nonneg (le_ciSup (bddAbove_range_dist hS q) a) 2
    have hq' := pow_le_pow_left₀ dist_nonneg (le_ciSup (bddAbove_range_dist hS q') a) 2
    rw [hRdef]
    linarith
  have hR : 0 ≤ R := (sq_nonneg _).trans (ha (Classical.arbitrary S))
  have hle : ⨆ a : S, dist m a ≤ √R :=
    ciSup_le fun a ↦ Real.le_sqrt_of_sq_le (ha a)
  calc (⨆ a : S, dist m a) ^ 2 ≤ √R ^ 2 :=
        pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ dist_nonneg) hle 2
    _ = R := Real.sq_sqrt hR

end TauCeti

open TauCeti

/-- **The variance inequality for circumcentres.** In a CAT(0) pseudometric space, if `c`
minimizes the circumradius `x ↦ ⨆ a : S, dist x a` of a nonempty bounded set `S`, then
`r_S(c)² + d(y, c)² ≤ r_S(y)²` for every `y`. No completeness is assumed. -/
theorem IsMinOn.iSup_dist_sq_add_dist_sq_le [IsCATZeroSpace X] {c : X}
    (hc : IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c) (hne : S.Nonempty) (hS : IsBounded S)
    (y : X) : (⨆ a : S, dist c a) ^ 2 + dist y c ^ 2 ≤ (⨆ a : S, dist y a) ^ 2 := by
  have hc2 : IsMinOn (fun x : X ↦ (⨆ a : S, dist x a) ^ 2) univ c :=
    isMinOn_univ_iff.2 fun x ↦ pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ dist_nonneg)
      (isMinOn_univ_iff.1 hc x) 2
  simpa using hc2.add_mul_dist_sq_le (c := 1) isGeodesicallyConvexSet_univ
    (fun _ _ _ _ _ _ h₁ h₂ ↦ iSup_dist_sq_le_of_dist_eq_half hne hS h₁ h₂) (mem_univ c)
    (mem_univ y)

/-- In a CAT(0) metric space, a point whose circumradius with respect to a nonempty bounded set
`S` is at most that of a minimizer `c` of the circumradius is `c` itself. No completeness is
assumed. -/
theorem IsMinOn.eq_of_iSup_dist_le {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {S : Set X}
    {c : X} (hc : IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c) (hne : S.Nonempty)
    (hS : IsBounded S) {y : X} (hy : ⨆ a : S, dist y a ≤ ⨆ a : S, dist c a) :
    y = c := by
  have h := hc.iSup_dist_sq_add_dist_sq_le hne hS y
  have h' := pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ dist_nonneg) hy 2
  have hsq : dist y c ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

namespace TauCeti

/-- **Existence of circumcentres.** In a complete CAT(0) pseudometric space, the circumradius
`x ↦ ⨆ a : S, dist x a` of a nonempty bounded set `S` attains its minimum. -/
theorem exists_circumcenter [IsCATZeroSpace X] [CompleteSpace X] (hne : S.Nonempty)
    (hS : IsBounded S) : ∃ c, IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c := by
  have hcont := (lipschitzWith_iSup_dist hne hS).continuous
  obtain ⟨c, -, hc⟩ := exists_isMinOn_of_midpoint (G := fun x : X ↦ (⨆ a : S, dist x a) ^ 2)
    isComplete_univ ⟨hne.some, mem_univ _⟩ isGeodesicallyConvexSet_univ
    ((hcont.pow 2).lowerSemicontinuous.lowerSemicontinuousOn univ) one_pos
    (fun _ _ _ _ _ _ h₁ h₂ ↦ iSup_dist_sq_le_of_dist_eq_half hne hS h₁ h₂)
  refine ⟨c, isMinOn_univ_iff.2 fun x ↦ ?_⟩
  exact (pow_le_pow_iff_left₀ (Real.iSup_nonneg fun _ ↦ dist_nonneg)
    (Real.iSup_nonneg fun _ ↦ dist_nonneg) two_ne_zero).1 (isMinOn_univ_iff.1 hc x)

/-- **Existence and uniqueness of circumcentres.** In a complete CAT(0) metric space, a nonempty
bounded set `S` has exactly one point minimizing its circumradius `x ↦ ⨆ a : S, dist x a`,
the centre of the smallest closed ball containing `S`. -/
theorem existsUnique_circumcenter {X : Type*} [MetricSpace X] [IsCATZeroSpace X] [CompleteSpace X]
    {S : Set X} (hne : S.Nonempty) (hS : IsBounded S) :
    ∃! c, IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c := by
  obtain ⟨c, hc⟩ := exists_circumcenter hne hS
  exact ⟨c, hc, fun _ hc' ↦ hc.eq_of_iSup_dist_le hne hS (isMinOn_univ_iff.1 hc' c)⟩

end TauCeti

/-- A group acting by isometries on a CAT(0) metric space and preserving a nonempty bounded set
`S` fixes every point minimizing the circumradius `x ↦ ⨆ a : S, dist x a` of `S`. No
completeness is assumed. -/
theorem IsMinOn.smul_eq_of_forall_smul_mem {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {S : Set X} {c : X}
    (hc : IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c) (hne : S.Nonempty)
    (hS : IsBounded S) (hGS : ∀ g : G, ∀ a ∈ S, g • a ∈ S) (g : G) : g • c = c := by
  have := hne.to_subtype
  -- Each `a ∈ S` is `g • b` with `b = g⁻¹ • a ∈ S`, so `r_S(g • c) ≤ r_S(c)`.
  refine hc.eq_of_iSup_dist_le hne hS (ciSup_le fun a ↦ ?_)
  calc dist (g • c) a = dist c (g⁻¹ • (a : X)) := by
        rw [← dist_smul g⁻¹, inv_smul_smul]
    _ ≤ ⨆ a : S, dist c a :=
        le_ciSup (TauCeti.bddAbove_range_dist hS c) ⟨_, hGS g⁻¹ a a.property⟩

namespace TauCeti

/-- **The Bruhat–Tits fixed point theorem.** A group acting by isometries on a complete CAT(0)
metric space with a bounded orbit has a fixed point: the circumcentre of that orbit. -/
theorem exists_forall_smul_eq_of_isBounded_orbit {X : Type*} [MetricSpace X] [IsCATZeroSpace X]
    [CompleteSpace X] {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {x₀ : X}
    (h : IsBounded (MulAction.orbit G x₀)) : ∃ c : X, ∀ g : G, g • c = c := by
  have hne : (MulAction.orbit G x₀).Nonempty := ⟨x₀, MulAction.mem_orbit_self x₀⟩
  obtain ⟨c, hc⟩ := exists_circumcenter hne h
  exact ⟨c, hc.smul_eq_of_forall_smul_mem hne h fun g _ ↦ MulAction.mem_orbit_of_mem_orbit g⟩

end TauCeti
