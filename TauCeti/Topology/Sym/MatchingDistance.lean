/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Dist
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
public import TauCeti.Topology.Sym.Basic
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
(`Sym.qDist_append_append_sq_of_forall_lt`).

For a pseudometric space `α` the matching distance is the distance of a pseudometric on `Sym α n`
(`Sym.instPseudoMetricSpace`, `Sym.dist_eq_qDist`), pulled back from the orbit space along the
homeomorphism `Sym.orbitRelQuotientHomeomorph`, so its topology is the quotient topology that
`Sym α n` already carries. Lipschitz maps into unordered tuples are therefore those of Mathlib's
`LipschitzOnWith`. The lemmas at the end of the file treat concatenations, `n` copies of one map, and
one-point tuples.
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

section Homeomorph

variable [TopologicalSpace α]

variable (p : ℝ≥0∞) (α n) in
/-- The orbit space of the permutation action on ℓᵖ is the symmetric power: the orbit of an ordered
tuple corresponds to its underlying unordered tuple. -/
noncomputable def orbitRelQuotientHomeomorph :
    orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (PiLp p fun _ : Fin n ↦ α) ≃ₜ Sym α n :=
  (isQuotientMap_ofFn.comp
    (PiLp.homeomorph p fun _ : Fin n ↦ α).isQuotientMap).orbitRelQuotientHomeomorph fun x y ↦ by
      rw [← orbitRel_apply, ← Quotient.eq]
      -- `PiLp.homeomorph` is `ofLp` by definition, and Mathlib has no lemma evaluating it
      exact (mk_toLp_eq_mk_toLp_iff (f := ofLp x) (g := ofLp y)).symm

/-- The orbit of the ordered tuple `f` corresponds to the unordered tuple of its entries. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk_toLp (p : ℝ≥0∞) (f : Fin n → α) :
    orbitRelQuotientHomeomorph α n p ⟦toLp p f⟧ = ofFn f :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ (toLp p f)

/-- The unordered tuple of the entries of `f` corresponds to the orbit of `f`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_ofFn (p : ℝ≥0∞) (f : Fin n → α) :
    (orbitRelQuotientHomeomorph α n p).symm (ofFn f) = ⟦toLp p f⟧ := by
  rw [Homeomorph.symm_apply_eq, orbitRelQuotientHomeomorph_mk_toLp]

end Homeomorph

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

/-- The matching distance of `n` copies of `a` and `n` copies of `b` is `√n * |dist a b|`. The
absolute value is for signed entry costs; in a pseudometric space `simp` removes it by
`abs_dist`. -/
@[simp]
theorem qDist_replicate (a b : α) : qDist (replicate n a) (replicate n b) = √n * |dist a b| := by
  have h := isLeast_qDist_sq (fun _ : Fin n ↦ a) fun _ ↦ b
  have h2 : qDist (replicate n a) (replicate n b) ^ 2 = n * dist a b ^ 2 := by
    simpa [ofFn_const] using h.1.choose_spec.symm
  rw [← Real.sqrt_sq (qDist_nonneg _ _), h2, Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq_eq_abs]

/-- On one-point tuples the matching distance is `|dist a b|`. The absolute value is for signed
entry costs; in a pseudometric space `simp` removes it by `abs_dist`. -/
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
  rw [hf, hg, ← ofFn_fin_append, ← ofFn_fin_append]
  refine (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2).trans_eq ?_
  simp only [PiLp.dist_sq_eq_castAdd_add_natAdd, Fin.append_left, Fin.append_right]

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
  rw [hh, PiLp.dist_sq_eq_castAdd_add_natAdd]
  simp only [Fin.append_left, Fin.append_right]
  exact add_le_add (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)
    (pow_le_pow_left₀ (qDist_nonneg _ _) (qDist_ofFn_le _ _) 2)

/-- If `|dist a b|` exceeds the matching distance of `s.append t` and `s'.append t'` for all `a ∈ s`
and `b ∈ t'`, measured from `s` to `t'`, then an optimal matching pairs `s` with `s'` and `t`
with `t'`, and the squared matching distance is the sum over the two parts. -/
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

/-- The matching distance makes the unordered tuples of points of a pseudometric space a
pseudometric space. Its topology is the quotient topology of `Sym.instTopologicalSpace`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (Sym α n) :=
  (orbitRelQuotientHomeomorph α n 2).symm.isEmbedding.comapPseudoMetricSpace

/-- The distance of the pseudometric space `Sym α n` is the matching distance, which is the `simp`
normal form. -/
@[simp]
theorem dist_eq_qDist (s t : Sym α n) : dist s t = qDist s t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  rw [← (orbitRelQuotientHomeomorph α n 2).symm.isEmbedding.to_isometry.dist_eq,
    orbitRelQuotientHomeomorph_symm_ofFn, orbitRelQuotientHomeomorph_symm_ofFn, qDist_ofFn]

/-- For a metric space `α` the matching distance makes `Sym α n` a metric space. -/
noncomputable instance instMetricSpace {β : Type*} [MetricSpace β] : MetricSpace (Sym β n) :=
  .ofT0PseudoMetricSpace _

/-- In a metric space the matching distance separates unordered tuples. -/
@[simp]
theorem qDist_eq_zero_iff {β : Type*} [MetricSpace β] {s t : Sym β n} :
    qDist s t = 0 ↔ s = t := by
  rw [← dist_eq_qDist, dist_eq_zero]

/-- In a seminormed additive commutative group the squared matching distance is the minimum
sum of squared displacements over permutations of the second tuple. -/
theorem isLeast_qDist_sq_norm {E : Type*} [SeminormedAddCommGroup E] (f g : Fin n → E) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ ∑ i, ‖f i - g (σ i)‖ ^ 2)
      (qDist (ofFn f) (ofFn g) ^ 2) := by
  simpa only [dist_eq_norm] using isLeast_qDist_sq f g

/-! ### Lipschitz maps -/

section Lipschitz

variable {X : Type*} [PseudoEMetricSpace X] {C : ℝ≥0} {B : Set X}

/-- Transport along an equality of lengths does not affect the Lipschitz property. -/
@[simp]
theorem lipschitzOnWith_cast_iff {m : ℕ} {f : X → Sym α n} (h : n = m) :
    LipschitzOnWith C (fun x ↦ Sym.cast h (f x)) B ↔ LipschitzOnWith C f B := by
  simp only [LipschitzOnWith, edist_dist, dist_eq_qDist, qDist_cast]

/-- Every map into tuples of no points is Lipschitz, with any constant. -/
@[simp]
theorem lipschitzOnWith_of_card_zero (f : X → Sym α 0) : LipschitzOnWith C f B :=
  fun x _ y _ ↦ by simp [Subsingleton.elim (f x) (f y)]

/-- For `0 < n`, the map `x ↦ {p x, …, p x}` with `n` copies of `p x` is Lipschitz with constant `C`
exactly when `p` is Lipschitz with constant `C / √n`. -/
theorem lipschitzOnWith_replicate_iff (hn : 0 < n) {p : X → α} :
    LipschitzOnWith C (fun x ↦ replicate n (p x)) B ↔ LipschitzOnWith (C / NNReal.sqrt n) p B := by
  have h : NNReal.sqrt n ≠ 0 := by simpa using hn.ne'
  have hedist (a b : α) : edist (replicate n a) (replicate n b) = NNReal.sqrt n * edist a b := by
    rw [edist_dist, edist_dist, dist_eq_qDist, qDist_replicate, abs_dist,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← NNReal.coe_natCast, ← Real.coe_sqrt,
      ENNReal.ofReal_coe_nnreal]
  simp only [LipschitzOnWith, hedist, ENNReal.coe_div h, ENNReal.mul_div_right_comm.symm,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 h)) (.inl ENNReal.coe_ne_top),
    mul_comm (edist (p _) (p _))]

/-- On one-point tuples the Lipschitz property for the matching distance is the usual one. -/
@[simp↓]
theorem lipschitzOnWith_oneEquiv_iff {f : X → α} :
    LipschitzOnWith C (fun x ↦ oneEquiv (f x)) B ↔ LipschitzOnWith C f B := by
  simp only [LipschitzOnWith, edist_dist, dist_eq_qDist, qDist_oneEquiv, abs_dist]

/-- The concatenation of two Lipschitz maps into unordered tuples is Lipschitz, with constant the
square root of the sum of the squares of their constants, which is at most their sum. -/
theorem _root_.LipschitzOnWith.sym_append {m : ℕ} {D : ℝ≥0} {f : X → Sym α m} {g : X → Sym α n}
    (hf : LipschitzOnWith C f B) (hg : LipschitzOnWith D g B) :
    LipschitzOnWith (NNReal.sqrt (C ^ 2 + D ^ 2)) (fun x ↦ (f x).append (g x)) B := by
  intro x hx y hy
  have hsq : edist ((f x).append (g x)) ((f y).append (g y)) ^ 2 ≤
      edist (f x) (f y) ^ 2 + edist (g x) (g y) ^ 2 := by
    simp only [edist_dist, dist_eq_qDist, ← ENNReal.ofReal_pow (qDist_nonneg _ _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (qDist_append_append_sq_le _ _ _ _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hsq.trans ?_)
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_pow,
    add_mul, ← mul_pow, ← mul_pow]
  gcongr
  exacts [hf hx hy, hg hx hy]

end Lipschitz

end Sym
