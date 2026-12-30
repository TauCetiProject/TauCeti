/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Dist
public import TauCeti.Data.Sym.Basic
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import TauCeti.GroupTheory.Perm.DomMulAct

/-!
# Quadratic matching distance on unordered tuples

Almgren's distance on Q-points (De Lellis–Spadaro 2011, Definition 0.2) minimizes
the ℓ² distance between ordered representatives. Permutations of the indices act on
ordered tuples by ℓ² isometries, and the matching distance is the orbit-space distance
of this action (`Sym.qDist_ofFn`), so its metric laws are those of the orbit space.
The definition uses only a distance on the entries. The orbit description requires a
pseudometric, and separation holds for metric spaces. We name the distance explicitly
to avoid installing a competing topology on symmetric powers.
-/

public section

open scoped ENNReal
open WithLp MulAction

namespace Sym

variable {α : Type*} {n : ℕ}

/-- Two ordered tuples lie in the same orbit of the permutation action on ℓᵖ exactly when they
have the same underlying unordered tuple. -/
theorem mk_toLp_eq_mk_toLp_iff {p : ℝ≥0∞} {f g : Fin n → α} :
    (⟦toLp p f⟧ : orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (PiLp p fun _ : Fin n ↦ α)) =
      ⟦toLp p g⟧ ↔ ofFn f = ofFn g := by
  rw [Quotient.eq, orbitRel_apply, mem_orbit_iff, eq_comm (a := ofFn f), ofFn_eq_ofFn_iff,
    DomMulAct.mk.symm.exists_congr_left]
  simp only [← toLp_smul, DomMulAct.perm_smul_eq_comp, (toLp_injective p).eq_iff,
    Equiv.symm_symm, Equiv.symm_apply_apply]

section

variable [Dist α]

/-- The least ℓ² distance between orderings of two unordered tuples. -/
noncomputable def qDist (s t : Sym α n) : ℝ :=
  sInf {r | ∃ f g : Fin n → α, ofFn f = s ∧ ofFn g = t ∧
    dist (toLp 2 f) (toLp 2 g) = r}

/-- The matching distance is the infimum of the ℓ² distances between orderings. -/
theorem qDist_def (s t : Sym α n) :
    qDist s t = sInf {r | ∃ f g : Fin n → α, ofFn f = s ∧ ofFn g = t ∧
      dist (toLp 2 f) (toLp 2 g) = r} :=
  (rfl)

/-- Fixing the first ordering, the matching cost is a minimum over the finite
permutation group, even for asymmetric entry costs. -/
theorem isLeast_qDist (f g : Fin n → α) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ dist (toLp 2 f) (toLp 2 (g ∘ σ)))
      (qDist (ofFn f) (ofFn g)) := by
  let cost := fun σ : Equiv.Perm (Fin n) ↦ dist (toLp 2 f) (toLp 2 (g ∘ σ))
  have hr := (Set.finite_range cost).isCompact.isLeast_sInf (Set.range_nonempty cost)
  suffices qDist (ofFn f) (ofFn g) = sInf (Set.range cost) by rw [this]; exact hr
  rw [qDist_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hr.1
    exact ⟨f, g ∘ σ, rfl, ofFn_comp_perm σ g, hσ⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    obtain ⟨σ, rfl⟩ := ofFn_eq_ofFn_iff.mp hu
    obtain ⟨τ, rfl⟩ := ofFn_eq_ofFn_iff.mp hv.symm
    apply hr.2
    refine ⟨σ.trans τ, ?_⟩
    simp only [cost, PiLp.dist_eq_sum (p := 2) (by norm_num), Function.comp_apply,
      Equiv.trans_apply]
    exact congrArg (fun x : ℝ ↦ x ^ (1 / (2 : ℝ≥0∞).toReal))
      (Equiv.sum_comp σ (fun i ↦ dist (u i) (g (τ i)) ^ (2 : ℝ≥0∞).toReal))

/-- Forgetting the order cannot increase the ℓ² distance. -/
theorem qDist_ofFn_le (f g : Fin n → α) :
    qDist (ofFn f) (ofFn g) ≤ dist (toLp 2 f) (toLp 2 g) :=
  (isLeast_qDist f g).2 ⟨Equiv.refl _, rfl⟩

/-- With the first ordering prescribed, the second tuple admits an optimal ordering. -/
theorem exists_qDist_eq_dist (f : Fin n → α) (t : Sym α n) :
    ∃ g : Fin n → α, ofFn g = t ∧ qDist (ofFn f) t = dist (toLp 2 f) (toLp 2 g) := by
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  obtain ⟨σ, hσ⟩ := (isLeast_qDist f g).1
  exact ⟨g ∘ σ, ofFn_comp_perm σ g, hσ.symm⟩

/-- The quadratic matching cost is nonnegative even for signed entry costs. -/
@[simp]
theorem qDist_nonneg (s t : Sym α n) : 0 ≤ qDist s t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, _, h⟩ := exists_qDist_eq_dist f t
  rw [h, PiLp.dist_eq_sum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

/-- The squared matching distance is the minimum sum of squared distances
over permutations of the second tuple, including in the presence of repeated points. -/
theorem isLeast_qDist_sq (f g : Fin n → α) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ ∑ i, dist (f i) (g (σ i)) ^ 2)
      (qDist (ofFn f) (ofFn g) ^ 2) := by
  have cost (σ : Equiv.Perm (Fin n)) :
      dist (toLp 2 f) (toLp 2 (g ∘ σ)) ^ 2 = ∑ i, dist (f i) (g (σ i)) ^ 2 := by
    simp only [PiLp.dist_sq_eq_sum_dist_sq, Function.comp_apply]
  constructor
  · obtain ⟨σ, hσ⟩ := (isLeast_qDist f g).1
    exact ⟨σ, by rw [← hσ, cost]⟩
  · rintro _ ⟨σ, rfl⟩
    refine le_of_le_of_eq ?_ (cost σ)
    rw [← ofFn_comp_perm σ g]
    exact pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le f (g ∘ σ)) 2

end

variable [PseudoMetricSpace α]

/-- The distance between two orbits of ordered tuples is attained by permuting the second. -/
private theorem exists_dist_mk_toLp_eq (f g : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n),
      dist (α := orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (PiLp 2 fun _ : Fin n ↦ α))
        ⟦toLp 2 f⟧ ⟦toLp 2 g⟧ = dist (toLp 2 f) (toLp 2 (g ∘ σ)) := by
  have : Finite (Equiv.Perm (Fin n))ᵈᵐᵃ := .of_equiv _ DomMulAct.mk
  obtain ⟨σ, hσ⟩ := orbitRel.Quotient.exists_dist_mk_mk_eq_of_finite
    (G := (Equiv.Perm (Fin n))ᵈᵐᵃ) (toLp 2 f) (toLp 2 g)
  exact ⟨DomMulAct.mk.symm σ, by
    rw [hσ, ← toLp_smul, DomMulAct.perm_smul_eq_comp]⟩

/-- The matching distance is the distance between the orbits of any two orderings under the
permutation action on ℓ². -/
theorem qDist_ofFn (f g : Fin n → α) :
    qDist (ofFn f) (ofFn g) =
      dist (α := orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (PiLp 2 fun _ : Fin n ↦ α))
        ⟦toLp 2 f⟧ ⟦toLp 2 g⟧ := by
  rw [qDist_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_dist_mk_toLp_eq f g
    exact ⟨f, g ∘ σ, rfl, ofFn_comp_perm σ g, hσ.symm⟩
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [← mk_toLp_eq_mk_toLp_iff.mpr hu, ← mk_toLp_eq_mk_toLp_iff.mpr hv]
    exact orbitRel.Quotient.dist_mk_mk_le _ _

/-- Matching distance is symmetric. -/
theorem qDist_comm (s t : Sym α n) : qDist s t = qDist t s := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  simp only [qDist_ofFn, dist_comm]

/-- The matching distance satisfies the triangle inequality. -/
theorem qDist_triangle (s t u : Sym α n) : qDist s u ≤ qDist s t + qDist t u := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  obtain ⟨h, rfl⟩ := ofFn_surjective u
  simpa only [qDist_ofFn] using dist_triangle _ _ _

/-- Every tuple has zero distance to itself. -/
@[simp]
theorem qDist_self (s : Sym α n) : qDist s s = 0 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  rw [qDist_ofFn, dist_self]

/-- In a metric space the matching distance separates unordered tuples. -/
@[simp]
theorem qDist_eq_zero_iff {β : Type*} [MetricSpace β] {s t : Sym β n} :
    qDist s t = 0 ↔ s = t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  have : Finite (Equiv.Perm (Fin n))ᵈᵐᵃ := .of_equiv _ DomMulAct.mk
  rw [qDist_ofFn, orbitRel.Quotient.dist_mk_mk_eq_zero_iff (Set.finite_range _).isClosed,
    mk_toLp_eq_mk_toLp_iff]

/-- In a seminormed group the squared matching distance is the minimum sum of squared
displacements over permutations of the second tuple. -/
theorem isLeast_qDist_sq_norm {E : Type*} [SeminormedAddCommGroup E] (f g : Fin n → E) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ ∑ i, ‖f i - g (σ i)‖ ^ 2)
      (qDist (ofFn f) (ofFn g) ^ 2) := by
  simpa only [dist_eq_norm] using isLeast_qDist_sq f g

end Sym
