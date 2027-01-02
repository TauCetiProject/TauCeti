/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Dist
public import TauCeti.Data.Sym.Basic
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
public import TauCeti.Topology.Sym.Basic
import TauCeti.GroupTheory.Perm.DomMulAct
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.Topology.Sym.Metric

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
to avoid installing a competing topology on symmetric powers; convergence in the quotient topology
is convergence of the matching distance to zero (`Sym.tendsto_nhds_iff_tendsto_qDist`).

`Sym.QLipschitzOnWith C f B` says that the map `f` into unordered tuples is Lipschitz on `B`, with
constant `C`, for the matching distance.
-/

public section

open scoped ENNReal NNReal Topology
open Filter WithLp MulAction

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
`b ∈ t`, and every `b ∈ t` some `a ∈ s`, with `|dist a b| ≤ qDist s t`. The entry costs need not be
nonnegative or symmetric, and nothing is claimed about `dist b a`. -/
theorem rel_abs_dist_le_qDist (s t : Sym α n) :
    Multiset.Rel (fun a b ↦ |dist a b| ≤ qDist s t) (s : Multiset α) t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl, h⟩ := exists_qDist_eq_dist f t
  refine rel_coe_ofFn_iff.2 ⟨g, rfl, fun i ↦ abs_le_of_sq_le_sq ?_ (qDist_nonneg _ _)⟩
  rw [h, PiLp.dist_sq_eq_sum_dist_sq]
  exact Finset.single_le_sum (f := fun i ↦ dist (f i) (g i) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- All tuples of no points are at matching distance zero. -/
@[simp]
theorem qDist_eq_zero_of_card_zero (s t : Sym α 0) : qDist s t = 0 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, -, h⟩ := exists_qDist_eq_dist f t
  rw [h, ← sq_eq_zero_iff, PiLp.dist_sq_eq_sum_dist_sq, Fin.sum_univ_zero]

/-- The matching distance of `n` copies of `a` and `n` copies of `b` is `√n` times the distance of
`a` and `b`. The absolute value is for signed entry costs; in a pseudometric space `simp` removes it
by `abs_dist`. -/
@[simp]
theorem qDist_replicate (a b : α) : qDist (replicate n a) (replicate n b) = √n * |dist a b| := by
  have h := isLeast_qDist_sq (fun _ : Fin n ↦ a) fun _ ↦ b
  have h2 : qDist (replicate n a) (replicate n b) ^ 2 = n * dist a b ^ 2 := by
    simpa [ofFn_const] using h.1.choose_spec.symm
  rw [← Real.sqrt_sq (qDist_nonneg _ _), h2, Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq_eq_abs]

/-- On one-point tuples the matching distance is the distance of the points, up to the sign of a
signed entry cost; in a pseudometric space `simp` removes the absolute value by `abs_dist`. -/
@[simp↓]
theorem qDist_oneEquiv (a b : α) : qDist (oneEquiv a) (oneEquiv b) = |dist a b| := by
  have h (a : α) : oneEquiv a = replicate 1 a := by rw [← ofFn_const, ofFn_eq_oneEquiv]
  simp [h]

variable {m : ℕ}

/-- Transport along an equality of lengths preserves the matching distance. -/
@[simp]
theorem qDist_cast (h : m = n) (s t : Sym α m) :
    qDist (Sym.cast h s) (Sym.cast h t) = qDist s t := by
  subst h
  simp only [Sym.cast_rfl]

/-! ### Concatenation -/

/-- The squared matching distance of two concatenated tuples is at most the sum of the squared
matching distances of their parts: matching the parts separately is one way of matching the
concatenated tuples. -/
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

/-- Every tuple `w` can be split as `s'.append t'` so that the squared matching distances of `s`
from `s'` and of `t` from `t'` add up to that of `s.append t` from `w`: cut `w` into the parts that
an optimal matching pairs with `s` and with `t`. -/
theorem exists_append_eq_and_qDist_sq_add_eq (s : Sym α m) (t : Sym α n) (w : Sym α (m + n)) :
    ∃ (s' : Sym α m) (t' : Sym α n), s'.append t' = w ∧
      qDist s s' ^ 2 + qDist t t' ^ 2 = qDist (s.append t) w ^ 2 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [← ofFn_fin_append]
  obtain ⟨h, rfl, hh⟩ := exists_qDist_eq_dist (Fin.append f g) w
  have happ : Fin.append (fun i ↦ h (Fin.castAdd n i)) (fun i ↦ h (Fin.natAdd m i)) = h :=
    Fin.append_castAdd_natAdd
  refine ⟨ofFn fun i ↦ h (Fin.castAdd n i), ofFn fun i ↦ h (Fin.natAdd m i),
    by rw [← ofFn_fin_append, happ], le_antisymm ?_ ?_⟩
  swap
  · simpa only [← ofFn_fin_append, happ] using qDist_append_append_sq_le (ofFn f)
      (ofFn fun i ↦ h (Fin.castAdd n i)) (ofFn g) (ofFn fun i ↦ h (Fin.natAdd m i))
  rw [hh, ← happ, PiLp.dist_sq_toLp_append, happ]
  exact add_le_add (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)
    (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)

/-- If every point of `s` is further from every point of `t'` than the matching distance of
`s.append t` and `s'.append t'`, then an optimal matching pairs `s` with `s'` and `t` with `t'`,
and the squared matching distance is the sum over the two parts. -/
theorem qDist_append_append_sq_of_forall_lt {s s' : Sym α m} {t t' : Sym α n}
    (h : ∀ a ∈ s, ∀ b ∈ t', qDist (s.append t) (s'.append t') < |dist a b|) :
    qDist (s.append t) (s'.append t') ^ 2 = qDist s s' ^ 2 + qDist t t' ^ 2 := by
  classical
  obtain ⟨s₁, t₁, hw, heq⟩ := exists_append_eq_and_qDist_sq_add_eq s t (s'.append t')
  have hs : qDist s s₁ ≤ qDist (s.append t) (s'.append t') :=
    le_of_sq_le_sq (le_of_add_le_of_nonneg_left heq.le (sq_nonneg _)) (qDist_nonneg _ _)
  -- the part `s₁` matched with `s` has no point in `t'`, so it is `s'`
  have hdisj (b : α) (hb : b ∈ s₁) : b ∉ t' := fun hbt ↦ by
    obtain ⟨a, ha, hab⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 (rel_abs_dist_le_qDist s s₁)) hb
    exact (h a ha b hbt).not_ge (hab.trans hs)
  have hsub : (s₁ : Multiset α) ≤ s' := by
    have h₀ : (s₁ : Multiset α) ∩ t' = 0 :=
      Multiset.inter_eq_zero_iff_disjoint.2 (Multiset.disjoint_left.2 fun {b} ↦ hdisj b)
    have h₁ := Multiset.inter_add_sub_of_add_eq_add (M := (t₁ : Multiset α)) (N := s₁) (P := s')
      (Q := t') (by rw [add_comm, ← coe_append, hw, coe_append])
    rw [h₀, zero_add] at h₁
    exact h₁ ▸ Multiset.sub_le_self _ _
  obtain rfl : s₁ = s' := Sym.coe_injective (Multiset.eq_of_le_of_card_le hsub (by simp))
  obtain rfl : t₁ = t' := (append_inj_right s₁).1 hw
  exact heq.symm

/-! ### Lipschitz maps -/

section QLipschitzOnWith

variable {X : Type*} [Dist X] {C : ℝ≥0} {f : X → Sym α n} {A B : Set X}

/-- The map `f` into unordered tuples is Lipschitz on `B` with constant `C` for the matching
distance. -/
def QLipschitzOnWith (C : ℝ≥0) (f : X → Sym α n) (B : Set X) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ≤ C * dist x y

theorem qLipschitzOnWith_iff :
    QLipschitzOnWith C f B ↔ ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ≤ C * dist x y :=
  .rfl

theorem QLipschitzOnWith.qDist_le (h : QLipschitzOnWith C f B) {x y : X} (hx : x ∈ B)
    (hy : y ∈ B) : qDist (f x) (f y) ≤ C * dist x y :=
  h x hx y hy

/-- A map that is Lipschitz on a set is so on every subset, with the same constant. -/
theorem QLipschitzOnWith.mono (h : QLipschitzOnWith C f B) (hAB : A ⊆ B) :
    QLipschitzOnWith C f A :=
  fun x hx y hy ↦ h x (hAB hx) y (hAB hy)

/-- Transport along an equality of lengths does not affect the Lipschitz property. -/
@[simp]
theorem qLipschitzOnWith_cast_iff (h : n = m) :
    QLipschitzOnWith C (fun x ↦ Sym.cast h (f x)) B ↔ QLipschitzOnWith C f B := by
  simp only [qLipschitzOnWith_iff, qDist_cast]

end QLipschitzOnWith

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

/-- **The matching distance describes the topology of the symmetric power**: a family of tuples
converges to `s` exactly when its matching distance from `s` tends to zero. -/
theorem tendsto_nhds_iff_tendsto_qDist {ι : Type*} {l : Filter ι} {t : ι → Sym α n} {s : Sym α n} :
    Tendsto t l (𝓝 s) ↔ Tendsto (fun i ↦ qDist s (t i)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_nhds_iff_rel_dist_lt.2 fun ε hε ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := ofFn_surjective s
    refine Tendsto.comp (g := qDist (ofFn f)) ?_ h
    rw [← isOpenQuotientMap_ofFn.map_nhds_eq f, tendsto_map'_iff]
    have hc : Tendsto (fun g : Fin n → α ↦ dist (toLp 2 f) (toLp 2 g)) (𝓝 f) (𝓝 0) := by
      have := (continuous_const.dist (PiLp.continuous_toLp 2 fun _ : Fin n ↦ α)).tendsto
        (x := f) (f := fun g ↦ dist (toLp 2 f) (toLp 2 g))
      rwa [dist_self] at this
    exact squeeze_zero (fun _ ↦ qDist_nonneg _ _) (fun g ↦ qDist_ofFn_le f g) hc
  · filter_upwards [h.eventually_lt_const hε] with i hi
    exact (rel_abs_dist_le_qDist s (t i)).mono fun a _ b _ hab ↦
      ((le_abs_self _).trans hab).trans_lt hi

/-- On one-point tuples the Lipschitz property for the matching distance is the usual one. -/
@[simp↓]
theorem qLipschitzOnWith_oneEquiv_iff {X : Type*} [PseudoMetricSpace X] {C : ℝ≥0} {f : X → α}
    {B : Set X} : QLipschitzOnWith C (fun x ↦ oneEquiv (f x)) B ↔ LipschitzOnWith C f B := by
  simp only [qLipschitzOnWith_iff, qDist_oneEquiv, abs_dist, lipschitzOnWith_iff_dist_le_mul]

/-- A map that is Lipschitz on a set for the matching distance is continuous on it. -/
theorem QLipschitzOnWith.continuousOn {X : Type*} [PseudoMetricSpace X] {C : ℝ≥0}
    {f : X → Sym α n} {B : Set X} (h : QLipschitzOnWith C f B) : ContinuousOn f B := by
  refine fun x hx ↦ tendsto_nhds_iff_tendsto_qDist.2 (squeeze_zero' (.of_forall fun _ ↦
    qDist_nonneg _ _) (eventually_mem_nhdsWithin.mono fun y hy ↦ h.qDist_le hx hy) ?_)
  have hc : Continuous fun y ↦ C * dist x y := by fun_prop
  simpa only [dist_self, mul_zero] using (hc.tendsto x).mono_left nhdsWithin_le_nhds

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
