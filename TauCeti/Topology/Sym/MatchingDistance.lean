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
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Quadratic matching distance on unordered tuples

Almgren's distance on Q-points (De Lellis–Spadaro 2011, Definition 0.2) minimizes
the ℓ² distance between ordered representatives. Permutations of the indices act on
ordered tuples by ℓ² isometries, and the matching distance is the orbit-space distance
of this action (`Sym.qDist_ofFn`), so its metric laws are those of the orbit space.
The definition uses only a distance on the entries. The orbit description requires a
pseudometric, and separation holds for metric spaces. Concatenating tuples adds at most the
squared distances of the parts (`Sym.qDist_append_append_sq_le`), with equality when the parts
are far enough apart for an optimal matching to respect them
(`Sym.qDist_append_append_sq_of_forall_lt`). We name the distance explicitly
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
  rw [Quotient.eq, orbitRel_apply, eq_comm (a := ofFn f), ofFn_eq_ofFn_iff,
    ← TauCeti.mem_orbit_domMulAct_iff]
  simp only [mem_orbit_iff, ← toLp_smul, (toLp_injective p).eq_iff]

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
  have hm := isLeast_qDist f g
  have hs := MonotoneOn.map_isLeast (f := fun x : ℝ ↦ x ^ 2)
    (fun _ hx _ _ h ↦ pow_le_pow_left₀ ((qDist_nonneg _ _).trans (hm.2 hx)) h 2) hm
  simpa only [← Set.range_comp', Function.comp_def, PiLp.dist_sq_eq_sum_dist_sq] using hs

/-- An optimal matching pairs the points of `s` with those of `t` at distances at most the matching
distance, measured from `s` to `t`: by `Multiset.exists_mem_of_rel_of_mem`, every `a ∈ s` has some
`b ∈ t`, and every `b ∈ t` some `a ∈ s`, with `dist a b ≤ qDist s t`. The entry costs need not be
symmetric, and nothing is claimed about `dist b a`. -/
theorem rel_dist_le_qDist (s t : Sym α n) :
    Multiset.Rel (fun a b ↦ dist a b ≤ qDist s t) (s : Multiset α) t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl, h⟩ := exists_qDist_eq_dist f t
  refine rel_coe_ofFn_iff.2 ⟨g, rfl, fun i ↦ le_of_sq_le_sq ?_ (qDist_nonneg _ _)⟩
  rw [h, PiLp.dist_sq_eq_sum_dist_sq]
  exact Finset.single_le_sum (f := fun i ↦ dist (f i) (g i) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-! ### Concatenation -/

variable {m : ℕ}

/-- Matching two parts separately is a way of matching the concatenated tuples. -/
theorem qDist_append_append_sq_le (s s' : Sym α m) (t t' : Sym α n) :
    qDist (s.append t) (s'.append t') ^ 2 ≤ qDist s s' ^ 2 + qDist t t' ^ 2 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  obtain ⟨f', rfl, hf⟩ := exists_qDist_eq_dist f s'
  obtain ⟨g', rfl, hg⟩ := exists_qDist_eq_dist g t'
  rw [hf, hg, ← PiLp.dist_sq_toLp_append, ← ofFn_fin_append, ← ofFn_fin_append]
  exact pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2

/-- The matching distance of two concatenated tuples is at most the sum of the matching distances
of their parts. -/
theorem qDist_append_append_le (s s' : Sym α m) (t t' : Sym α n) :
    qDist (s.append t) (s'.append t') ≤ qDist s s' + qDist t t' := by
  refine le_of_sq_le_sq ?_ (add_nonneg (qDist_nonneg _ _) (qDist_nonneg _ _))
  nlinarith [qDist_append_append_sq_le s s' t t',
    mul_nonneg (qDist_nonneg s s') (qDist_nonneg t t')]

/-- An optimal matching of a concatenated tuple `s.append t` with a tuple `w` cuts `w` into the
part matched with `s` and the part matched with `t`. -/
theorem exists_append_eq_and_qDist_sq_add_le (s : Sym α m) (t : Sym α n) (w : Sym α (m + n)) :
    ∃ (s' : Sym α m) (t' : Sym α n), s'.append t' = w ∧
      qDist s s' ^ 2 + qDist t t' ^ 2 ≤ qDist (s.append t) w ^ 2 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [← ofFn_fin_append]
  obtain ⟨h, rfl, hh⟩ := exists_qDist_eq_dist (Fin.append f g) w
  have happ : Fin.append (fun i ↦ h (Fin.castAdd n i)) (fun i ↦ h (Fin.natAdd m i)) = h :=
    Fin.append_castAdd_natAdd
  refine ⟨ofFn fun i ↦ h (Fin.castAdd n i), ofFn fun i ↦ h (Fin.natAdd m i),
    by rw [← ofFn_fin_append, happ], ?_⟩
  rw [hh, ← happ, PiLp.dist_sq_toLp_append, happ]
  exact add_le_add (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)
    (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)

/-- If every point of `s` is further from every point of `t'` than the matching distance of
`s.append t` and `s'.append t'`, then an optimal matching pairs `s` with `s'` and `t` with `t'`,
and the squared matching distance is the sum over the two parts. -/
theorem qDist_append_append_sq_of_forall_lt {s s' : Sym α m} {t t' : Sym α n}
    (h : ∀ a ∈ s, ∀ b ∈ t', qDist (s.append t) (s'.append t') < dist a b) :
    qDist (s.append t) (s'.append t') ^ 2 = qDist s s' ^ 2 + qDist t t' ^ 2 := by
  classical
  refine le_antisymm (qDist_append_append_sq_le s s' t t') ?_
  obtain ⟨s₁, t₁, hw, hle⟩ := exists_append_eq_and_qDist_sq_add_le s t (s'.append t')
  have hs : qDist s s₁ ≤ qDist (s.append t) (s'.append t') :=
    le_of_sq_le_sq (le_of_add_le_of_nonneg_left hle (sq_nonneg _)) (qDist_nonneg _ _)
  -- the part `s₁` matched with `s` has no point in `t'`, so it is `s'`
  have hdisj (b : α) (hb : b ∈ s₁) : b ∉ t' := fun hbt ↦ by
    obtain ⟨a, ha, hab⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 (rel_dist_le_qDist s s₁)) hb
    exact (h a ha b hbt).not_ge (hab.trans hs)
  have hsub : (s₁ : Multiset α) ≤ s' := by
    have h₁ : (s₁ : Multiset α) ≤ (s' + t' : Multiset α).filter (· ∉ (t' : Multiset α)) :=
      Multiset.le_filter.2 ⟨by rw [← coe_append, ← hw, coe_append]; exact Multiset.le_add_right _ _,
        hdisj⟩
    rw [Multiset.filter_add, Multiset.filter_eq_nil.2 fun b hb ↦ not_not.2 hb, add_zero] at h₁
    exact h₁.trans (Multiset.filter_le _ _)
  obtain rfl : s₁ = s' := Sym.coe_injective (Multiset.eq_of_le_of_card_le hsub (by simp))
  obtain rfl : t₁ = t' := (append_inj_right s₁).1 hw
  exact hle

end

variable [PseudoMetricSpace α]

/-- The matching distance is the distance between the orbits of any two orderings under the
permutation action on ℓ². -/
theorem qDist_ofFn (f g : Fin n → α) :
    qDist (ofFn f) (ofFn g) =
      dist (α := orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (PiLp 2 fun _ : Fin n ↦ α))
        ⟦toLp 2 f⟧ ⟦toLp 2 g⟧ := by
  rw [← (isLeast_qDist f g).csInf_eq, sInf_range, orbitRel.Quotient.dist_mk_mk]
  refine DomMulAct.mk.iInf_congr fun σ ↦ ?_
  rw [← toLp_smul, DomMulAct.perm_smul_eq_comp, Equiv.symm_apply_apply]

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

/-- The matching distance of `n` copies of `a` and `n` copies of `b` is `√n` times the distance of
`a` and `b`. -/
@[simp]
theorem qDist_replicate (a b : α) : qDist (replicate n a) (replicate n b) = √n * dist a b := by
  have h := isLeast_qDist_sq (fun _ : Fin n ↦ a) fun _ ↦ b
  have h2 : qDist (replicate n a) (replicate n b) ^ 2 = n * dist a b ^ 2 := by
    simpa [ofFn_const] using h.1.choose_spec.symm
  rw [← Real.sqrt_sq (qDist_nonneg _ _), h2, Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq dist_nonneg]

/-- On one-point tuples the matching distance is the distance. -/
@[simp↓]
theorem qDist_oneEquiv (a b : α) : qDist (oneEquiv a) (oneEquiv b) = dist a b := by
  have h (a : α) : oneEquiv a = replicate 1 a := by rw [← ofFn_const, ofFn_eq_oneEquiv]
  simp [h]

/-- In a metric space the matching distance separates unordered tuples. -/
@[simp]
theorem qDist_eq_zero_iff {β : Type*} [MetricSpace β] {s t : Sym β n} :
    qDist s t = 0 ↔ s = t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  have : Finite (Equiv.Perm (Fin n))ᵈᵐᵃ := .of_equiv _ DomMulAct.mk
  rw [qDist_ofFn, orbitRel.Quotient.dist_mk_mk_eq_zero_iff (Set.finite_range _).isClosed,
    mk_toLp_eq_mk_toLp_iff]

/-- In a seminormed additive commutative group the squared matching distance is the minimum
sum of squared displacements over permutations of the second tuple. -/
theorem isLeast_qDist_sq_norm {E : Type*} [SeminormedAddCommGroup E] (f g : Fin n → E) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ ∑ i, ‖f i - g (σ i)‖ ^ 2)
      (qDist (ofFn f) (ofFn g) ^ 2) := by
  simpa only [dist_eq_norm] using isLeast_qDist_sq f g

end Sym
