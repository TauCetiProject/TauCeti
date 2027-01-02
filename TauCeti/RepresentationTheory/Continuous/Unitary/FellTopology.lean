/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.Dual
public import TauCeti.RepresentationTheory.Continuous.Unitary.WeakContainment.Basic

/-!
# The Fell topology on the unitary dual

Let `G` be a topological group and `TauCeti.UnitaryDual G` its unitary dual. For a representation
`σ`, a finite set `s` of vectors of `σ`, a compact set `Q ⊆ G` and `ε > 0`, the set
`TauCeti.UnitaryDual.fellNhd σ s Q ε` consists of the classes `y` of the dual such that every
coefficient `g ↦ ⟪v, σ g v⟫`, `v ∈ s`, is within `ε` on `Q` of a finite sum of diagonal coefficients
of the representative `rep y`. The sets `fellNhd (rep x) s Q ε` form a basis of a topology on the
dual, the *Fell topology* (Bekka–de la Harpe–Valette, Definition F.2.1). A class `y` is close to
`x` when finitely many coefficients of `x` are approximated, uniformly on a compact set, by sums of
coefficients of `y`; this is the topology in which a unitary representation can be a limit of
others, for instance the trivial representation of `ℤ` as a limit of nontrivial characters. It is
unrelated to the Fell topology on the closed subsets of a space, `TauCeti.fellTopology`.

The sets `fellNhd (rep x) s Q ε` are open by definition of the topology. On a group with
separately continuous multiplication, where the representatives are strongly continuous, every
`fellNhd σ s Q ε` with `σ` strongly continuous and `Q` compact is open, and the sets
`fellNhd σ s Q ε` with `σ` unitarily equivalent to `rep x` form a basis of neighbourhoods of `x`.
The proof that they form a basis transfers approximations: if sums of coefficients of `y`
approximate the coefficients of `x` with some room to spare, then classes close enough to `y`
approximate the finitely many coefficients of `y` involved, and hence those of `x`.

Closures are described by weak containment: if a class lies in the closure of the classes of a
family `(πᵢ)` of strongly continuous topologically irreducible unitary representations, its
representative is weakly contained in the family. In particular the limit of a convergent net of
classes is weakly contained in the subfamily indexed by any set of indices the net visits
frequently, the easy half of Bekka–de la Harpe–Valette, Proposition F.2.2; the converse needs the
irreducibility of the limit and is not proved here. The *support* of a representation `π`, the set
`ContRepresentation.dualSupport π` of classes whose representatives are weakly contained in `π`, is
closed (Bekka–de la Harpe–Valette, Definition F.2.6).

## Main declarations

* `TauCeti.UnitaryDual.fellNhd`: the basic neighbourhoods, with `mem_fellNhd_iff` and
  `mem_fellNhd_ofRep_iff`, computing membership from any irreducible representative.
* `TauCeti.UnitaryDual.instTopologicalSpace`: the Fell topology, with its definition
  `TauCeti.UnitaryDual.instTopologicalSpace_eq_generateFrom`, the basis
  `TauCeti.UnitaryDual.isTopologicalBasis_fellNhd`, the neighbourhood bases
  `TauCeti.UnitaryDual.nhds_basis_fellNhd`, `TauCeti.UnitaryDual.mem_nhds_iff` and
  `TauCeti.UnitaryDual.mem_nhds_iff_of_unitarilyEquivalent`, and openness
  `TauCeti.UnitaryDual.isOpen_fellNhd`.
* `TauCeti.UnitaryDual.mem_closure_iff` and `TauCeti.UnitaryDual.isOpen_singleton_iff`: closure
  and isolated points in terms of basic neighbourhoods.
* `TauCeti.UnitaryDual.weaklyContainedInFamily_of_mem_closure` and
  `TauCeti.UnitaryDual.weaklyContainedInFamily_of_tendsto`: limits are weakly contained.
* `ContRepresentation.dualSupport` and `ContRepresentation.isClosed_dualSupport`: the support of a
  representation in the unitary dual is closed.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix F.2: Definition F.2.1,
  Proposition F.2.2 and Definition F.2.6.
-/

public section

noncomputable section

open Filter Topology TopologicalSpace ContRepresentation
open scoped InnerProductSpace

namespace TauCeti

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace UnitaryDual

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Basic neighbourhoods -/

/-- The set `W(σ, s, Q, ε)` of classes `y` of the unitary dual such that for every `v ∈ s` the
coefficient `g ↦ ⟪v, σ g v⟫` is within `ε` on `Q` of a finite sum of diagonal coefficients of the
representative `rep y`. It is defined for any `σ`, `Q` and `ε`, but is a basic neighbourhood of the
Fell topology only in the setting of Bekka–de la Harpe–Valette, Definition F.2.1: it is open when
`σ` is strongly continuous, `Q` is compact and multiplication on `G` is separately continuous
(`TauCeti.UnitaryDual.isOpen_fellNhd`), and, if moreover `ε > 0`, it is a neighbourhood of every
class whose representative is unitarily equivalent to `σ`
(`TauCeti.UnitaryDual.mem_nhds_iff_of_unitarilyEquivalent`). -/
def fellNhd (σ : ContRepresentation ℂ G V) (s : Finset V) (Q : Set G) (ε : ℝ) :
    Set (UnitaryDual G) :=
  {y | ∀ v ∈ s, ∃ (n : ℕ) (w : Fin n → RepSpace G y),
    ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ∑ j, ⟪w j, rep y g (w j)⟫_ℂ‖ < ε}

variable {σ : ContRepresentation ℂ G V} {τ : ContRepresentation ℂ G W} {s : Finset V}
  {Q : Set G} {ε : ℝ} {x y : UnitaryDual G}

/-- Membership in a basic neighbourhood, written out. -/
theorem mem_fellNhd_iff : y ∈ fellNhd σ s Q ε ↔ ∀ v ∈ s, ∃ (n : ℕ) (w : Fin n → RepSpace G y),
    ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ∑ j, ⟪w j, rep y g (w j)⟫_ℂ‖ < ε :=
  Iff.rfl

/-- The basic neighbourhood defined by no vectors is the whole unitary dual. -/
@[simp]
theorem fellNhd_empty (σ : ContRepresentation ℂ G V) (Q : Set G) (ε : ℝ) :
    fellNhd σ ∅ Q ε = Set.univ :=
  Set.eq_univ_of_forall fun _ v hv ↦ absurd hv (Finset.notMem_empty v)

/-- The basic neighbourhood defined by a union of two sets of vectors is the intersection of the
two basic neighbourhoods. -/
theorem fellNhd_union [DecidableEq V] (σ : ContRepresentation ℂ G V) (s t : Finset V) (Q : Set G)
    (ε : ℝ) : fellNhd σ (s ∪ t) Q ε = fellNhd σ s Q ε ∩ fellNhd σ t Q ε := by
  ext y
  simp only [Set.mem_inter_iff, mem_fellNhd_iff, Finset.mem_union, or_imp, forall_and]

/-- Basic neighbourhoods shrink when the set of vectors or the compact set grows, or the error
shrinks. -/
theorem fellNhd_subset_fellNhd {s' : Finset V} {Q' : Set G} {ε' : ℝ} (hs : s ⊆ s') (hQ : Q ⊆ Q')
    (hε : ε' ≤ ε) : fellNhd σ s' Q' ε' ⊆ fellNhd σ s Q ε := fun _ hy v hv ↦
  let ⟨n, w, hw⟩ := hy v (hs hv)
  ⟨n, w, fun g hg ↦ (hw g (hQ hg)).trans_le hε⟩

omit [TopologicalSpace G] in
/-- Finite sums of diagonal coefficients transfer along a unitary equivalence: a property of
functions on `G` holding for such a sum of the first representation holds for such a sum of the
second. -/
private theorem exists_sum_inner_apply_of_unitarilyEquivalent {X X' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup X']
    [InnerProductSpace ℂ X'] {ρ : ContRepresentation ℂ G X} {ρ' : ContRepresentation ℂ G X'}
    (h : ρ.UnitarilyEquivalent ρ') {P : (G → ℂ) → Prop}
    (hP : ∃ (n : ℕ) (w : Fin n → X), P fun g ↦ ∑ j, ⟪w j, ρ g (w j)⟫_ℂ) :
    ∃ (n : ℕ) (w : Fin n → X'), P fun g ↦ ∑ j, ⟪w j, ρ' g (w j)⟫_ℂ := by
  obtain ⟨n, w, hw⟩ := hP
  choose f _ hf using h.exists_norm_eq_and_inner_eq
  exact ⟨n, f ∘ w, by simpa only [Function.comp_apply, hf] using hw⟩

/-- A class whose representative is unitarily equivalent to `σ` lies in every basic neighbourhood
of `σ` with positive error. -/
theorem mem_fellNhd_of_unitarilyEquivalent (h : (rep x).UnitarilyEquivalent σ) (s : Finset V)
    (Q : Set G) (hε : 0 < ε) : x ∈ fellNhd σ s Q ε := fun v _ ↦
  exists_sum_inner_apply_of_unitarilyEquivalent h.symm
    (P := fun ψ ↦ ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ψ g‖ < ε) ⟨1, fun _ ↦ v, fun g _ ↦ by simpa using hε⟩

/-- A class lies in every basic neighbourhood of its representative with positive error. -/
theorem mem_fellNhd_rep_self (s : Finset (RepSpace G x)) (Q : Set G) (hε : 0 < ε) :
    x ∈ fellNhd (rep x) s Q ε :=
  mem_fellNhd_of_unitarilyEquivalent (.refl _) s Q hε

/-- Basic neighbourhoods of unitarily equivalent representations agree: those of `σ` are those of
`τ`, for the transported sets of vectors. -/
theorem _root_.ContRepresentation.UnitarilyEquivalent.exists_fellNhd_eq
    (h : σ.UnitarilyEquivalent τ) (s : Finset V) (Q : Set G) (ε : ℝ) :
    ∃ t : Finset W, fellNhd τ t Q ε = fellNhd σ s Q ε := by
  classical
  choose w _ hw using h.exists_norm_eq_and_inner_eq
  refine ⟨s.image w, Set.ext fun y ↦ ?_⟩
  simp only [mem_fellNhd_iff, Finset.forall_mem_image, hw]

/-- Membership in a basic neighbourhood can be computed with any strongly continuous topologically
irreducible unitary representative of the class. -/
theorem mem_fellNhd_ofRep_iff [SeparatelyContinuousMul G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ π g v) (hirr : π.IsTopologicallyIrreducible) :
    ofRep π hπ hc hirr ∈ fellNhd σ s Q ε ↔ ∀ v ∈ s, ∃ (n : ℕ) (w : Fin n → H),
      ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ∑ j, ⟪w j, π g (w j)⟫_ℂ‖ < ε :=
  forall₂_congr fun v _ ↦
    ⟨exists_sum_inner_apply_of_unitarilyEquivalent (unitarilyEquivalent_rep_ofRep hπ hc hirr)
      (P := fun ψ ↦ ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ψ g‖ < ε),
      exists_sum_inner_apply_of_unitarilyEquivalent (unitarilyEquivalent_rep_ofRep hπ hc hirr).symm
        (P := fun ψ ↦ ∀ g ∈ Q, ‖⟪v, σ g v⟫_ℂ - ψ g‖ < ε)⟩

/-! ### Transferring approximations -/

omit [TopologicalSpace G] in
/-- If each of finitely many diagonal coefficients of `ρ` is within `δ` on `Q` of a finite sum of
diagonal coefficients of `τ`, then so is their sum, within `n * δ`. -/
private theorem exists_sum_inner_apply_sub_sum_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] {ρ : ContRepresentation ℂ G W} {τ : ContRepresentation ℂ G X}
    {n : ℕ} (w : Fin n → W) {δ : ℝ} (h : ∀ j, ∃ (m : ℕ) (u : Fin m → X),
      ∀ g ∈ Q, ‖⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪u k, τ g (u k)⟫_ℂ‖ < δ) :
    ∃ (m : ℕ) (u : Fin m → X),
      ∀ g ∈ Q, ‖∑ j, ⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪u k, τ g (u k)⟫_ℂ‖ ≤ n * δ := by
  choose m u hu using h
  obtain ⟨p, u', hu'⟩ := mem_diagonalCoeffSums_iff.1 (sum_mem fun j _ ↦
    mem_diagonalCoeffSums_iff.2 ⟨m j, fun k ↦ ⟨(), u j k⟩, fun _ ↦ rfl⟩ :
      (∑ j, fun g ↦ ∑ k, ⟪u j k, τ g (u j k)⟫_ℂ) ∈ diagonalCoeffSums fun _ : Unit ↦ τ)
  refine ⟨p, fun k ↦ (u' k).2, fun g hg ↦ ?_⟩
  have hsum : ∑ k, ⟪(u' k).2, τ g (u' k).2⟫_ℂ = ∑ j, ∑ k, ⟪u j k, τ g (u j k)⟫_ℂ := by
    rw [← hu' g, Finset.sum_apply]
  calc ‖∑ j, ⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪(u' k).2, τ g (u' k).2⟫_ℂ‖
      = ‖∑ j, (⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪u j k, τ g (u j k)⟫_ℂ)‖ := by
        rw [hsum, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ‖⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪u j k, τ g (u j k)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ ↦ (hu j g hg).le
    _ = n * δ := by simp

/-- Classes close enough to a representation `ρ` approximate every finite sum of diagonal
coefficients of `ρ`: for each such sum and each `η > 0` there are a finite set `t` and a `δ > 0`
such that every class in `fellNhd ρ t Q δ` approximates the sum within `η` on `Q`. -/
private theorem exists_forall_mem_fellNhd_sum_approx (ρ : ContRepresentation ℂ G W) {n : ℕ}
    (w : Fin n → W) (Q : Set G) {η : ℝ} (hη : 0 < η) :
    ∃ (t : Finset W) (δ : ℝ), 0 < δ ∧ ∀ y ∈ fellNhd ρ t Q δ, ∃ (m : ℕ) (u : Fin m → RepSpace G y),
      ∀ g ∈ Q, ‖∑ j, ⟪w j, ρ g (w j)⟫_ℂ - ∑ k, ⟪u k, rep y g (u k)⟫_ℂ‖ < η := by
  classical
  refine ⟨Finset.univ.image w, η / (n + 1), by positivity, fun y hy ↦ ?_⟩
  obtain ⟨m, u, hu⟩ := exists_sum_inner_apply_sub_sum_le w fun j ↦
    hy (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j))
  refine ⟨m, u, fun g hg ↦ (hu g hg).trans_lt ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

variable [SeparatelyContinuousMul G]

/-- The single-vector case of `exists_fellNhd_rep_subset`: the approximation of one coefficient
has room to spare on the compact set `Q`, which absorbs the error of approximating the finitely
many coefficients of `rep y` involved. -/
private theorem exists_fellNhd_rep_subset_singleton (hσ : ∀ v, Continuous fun g ↦ σ g v)
    (hQ : IsCompact Q) {v : V} (hy : y ∈ fellNhd σ {v} Q ε) :
    ∃ (t : Finset (RepSpace G y)) (δ : ℝ), 0 < δ ∧ fellNhd (rep y) t Q δ ⊆ fellNhd σ {v} Q ε := by
  obtain ⟨n, w, hw⟩ := hy v (Finset.mem_singleton_self v)
  have hcont : Continuous fun g ↦ ε - ‖⟪v, σ g v⟫_ℂ - ∑ j, ⟪w j, rep y g (w j)⟫_ℂ‖ :=
    continuous_const.sub ((continuous_const.inner (hσ v)).sub
      (continuous_finsetSum (f := fun j g ↦ ⟪w j, rep y g (w j)⟫_ℂ) _
        fun j _ ↦ continuous_const.inner (continuous_rep_apply y (w j)))).norm
  obtain ⟨e, he, heQ⟩ := hQ.exists_forall_le' hcont.continuousOn fun g hg ↦ sub_pos.2 (hw g hg)
  obtain ⟨t, δ, hδ, ht⟩ := exists_forall_mem_fellNhd_sum_approx (rep y) w Q he
  refine ⟨t, δ, hδ, fun z hz v' hv' ↦ ?_⟩
  rw [Finset.mem_singleton.1 hv']
  obtain ⟨m, u, hu⟩ := ht z hz
  refine ⟨m, u, fun g hg ↦ (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j, ⟪w j, rep y g (w j)⟫_ℂ) _).trans_lt ?_⟩
  linarith [heQ g hg, hu g hg]

/-- If `y` lies in a basic neighbourhood of a strongly continuous representation `σ` with compact
`Q`, then some basic neighbourhood of the representative `rep y`, with the same compact set, lies
inside it. -/
private theorem exists_fellNhd_rep_subset (hσ : ∀ v, Continuous fun g ↦ σ g v) (hQ : IsCompact Q)
    (hy : y ∈ fellNhd σ s Q ε) :
    ∃ (t : Finset (RepSpace G y)) (δ : ℝ), 0 < δ ∧ fellNhd (rep y) t Q δ ⊆ fellNhd σ s Q ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, 1, one_pos, by simp⟩
  | insert v s _ ih =>
    rw [Finset.insert_eq, fellNhd_union] at hy ⊢
    obtain ⟨t₁, δ₁, hδ₁, h₁⟩ := exists_fellNhd_rep_subset_singleton hσ hQ hy.1
    obtain ⟨t₂, δ₂, hδ₂, h₂⟩ := ih hy.2
    exact ⟨t₁ ∪ t₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦
      ⟨h₁ (fellNhd_subset_fellNhd Finset.subset_union_left le_rfl (min_le_left _ _) hz),
        h₂ (fellNhd_subset_fellNhd Finset.subset_union_right le_rfl (min_le_right _ _) hz)⟩⟩

end UnitaryDual

/-! ### The Fell topology -/

open UnitaryDual

/-- **The Fell topology** on the unitary dual, generated by the basic neighbourhoods
`TauCeti.UnitaryDual.fellNhd (rep x) s Q ε` with `Q` compact and `ε > 0`: a class `y` is close to
`x` when finitely many coefficients of `x` are approximated, uniformly on a compact set, by finite
sums of coefficients of `y`. These sets form a basis of the topology when multiplication on `G` is
separately continuous (`TauCeti.UnitaryDual.isTopologicalBasis_fellNhd`). -/
instance UnitaryDual.instTopologicalSpace : TopologicalSpace (UnitaryDual G) :=
  .generateFrom {U | ∃ (x : UnitaryDual G) (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ),
    IsCompact Q ∧ 0 < ε ∧ fellNhd (rep x) s Q ε = U}

namespace UnitaryDual

variable {s : Finset V} {Q : Set G} {ε : ℝ} {x : UnitaryDual G}

variable (G) in
/-- The Fell topology is generated by the basic neighbourhoods `fellNhd (rep x) s Q ε` with `Q`
compact and `ε > 0`, on any topological group. -/
theorem instTopologicalSpace_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (UnitaryDual G)) =
      .generateFrom {U | ∃ (x : UnitaryDual G) (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ),
        IsCompact Q ∧ 0 < ε ∧ fellNhd (rep x) s Q ε = U} :=
  rfl

/-- The basic neighbourhoods of representatives are open. -/
theorem isOpen_fellNhd_rep (x : UnitaryDual G) (s : Finset (RepSpace G x)) (hQ : IsCompact Q)
    (hε : 0 < ε) : IsOpen (fellNhd (rep x) s Q ε) :=
  isOpen_generateFrom_of_mem ⟨x, s, Q, ε, hQ, hε, rfl⟩

variable [SeparatelyContinuousMul G]

/-- On a group with separately continuous multiplication, the basic neighbourhoods
`fellNhd (rep x) s Q ε`, with `Q` compact and `ε > 0`, form a basis of the Fell topology. -/
theorem isTopologicalBasis_fellNhd :
    IsTopologicalBasis {U : Set (UnitaryDual G) | ∃ (x : UnitaryDual G)
      (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ),
        IsCompact Q ∧ 0 < ε ∧ fellNhd (rep x) s Q ε = U} where
  exists_subset_inter := by
    classical
    rintro _ ⟨x₁, s₁, Q₁, ε₁, hQ₁, -, rfl⟩ _ ⟨x₂, s₂, Q₂, ε₂, hQ₂, -, rfl⟩ y ⟨hy₁, hy₂⟩
    obtain ⟨t₁, δ₁, hδ₁, h₁⟩ := exists_fellNhd_rep_subset (continuous_rep_apply x₁) hQ₁ hy₁
    obtain ⟨t₂, δ₂, hδ₂, h₂⟩ := exists_fellNhd_rep_subset (continuous_rep_apply x₂) hQ₂ hy₂
    refine ⟨_, ⟨y, t₁ ∪ t₂, Q₁ ∪ Q₂, min δ₁ δ₂, hQ₁.union hQ₂, lt_min hδ₁ hδ₂, rfl⟩,
      mem_fellNhd_rep_self _ _ (lt_min hδ₁ hδ₂), fun z hz ↦ ⟨h₁ ?_, h₂ ?_⟩⟩
    · exact fellNhd_subset_fellNhd Finset.subset_union_left Set.subset_union_left
        (min_le_left _ _) hz
    · exact fellNhd_subset_fellNhd Finset.subset_union_right Set.subset_union_right
        (min_le_right _ _) hz
  sUnion_eq := Set.eq_univ_of_forall fun y ↦
    ⟨_, ⟨y, ∅, ∅, 1, isCompact_empty, one_pos, rfl⟩, by simp⟩
  eq_generateFrom := instTopologicalSpace_eq_generateFrom G

/-- **The basic neighbourhoods of a class.** A set is a neighbourhood of `x` exactly when it
contains a basic neighbourhood `fellNhd (rep x) s Q ε` of the representative of `x`, with `Q`
compact and `ε > 0`. -/
theorem mem_nhds_iff {U : Set (UnitaryDual G)} :
    U ∈ 𝓝 x ↔ ∃ (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ),
      IsCompact Q ∧ 0 < ε ∧ fellNhd (rep x) s Q ε ⊆ U := by
  rw [isTopologicalBasis_fellNhd.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨x', s', Q', ε', hQ', -, rfl⟩, hx, hU⟩
    obtain ⟨t, δ, hδ, h⟩ := exists_fellNhd_rep_subset (continuous_rep_apply x') hQ' hx
    exact ⟨t, Q', δ, hQ', hδ, h.trans hU⟩
  · rintro ⟨s, Q, ε, hQ, hε, hU⟩
    exact ⟨_, ⟨x, s, Q, ε, hQ, hε, rfl⟩, mem_fellNhd_rep_self s Q hε, hU⟩

/-- The basic neighbourhoods `fellNhd (rep x) s Q ε`, with `Q` compact and `ε > 0`, form a basis of
the neighbourhood filter of `x`. -/
theorem nhds_basis_fellNhd (x : UnitaryDual G) :
    (𝓝 x).HasBasis (fun p : Finset (RepSpace G x) × Set G × ℝ ↦ IsCompact p.2.1 ∧ 0 < p.2.2)
      fun p ↦ fellNhd (rep x) p.1 p.2.1 p.2.2 :=
  ⟨fun _ ↦ mem_nhds_iff.trans <| by simp only [Prod.exists, and_assoc]⟩

/-- On a group with separately continuous multiplication, every basic neighbourhood of a strongly
continuous representation with a compact set is open. -/
theorem isOpen_fellNhd {σ : ContRepresentation ℂ G V} (hσ : ∀ v, Continuous fun g ↦ σ g v)
    (s : Finset V) (hQ : IsCompact Q) (ε : ℝ) : IsOpen (fellNhd σ s Q ε) :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦
    let ⟨t, δ, hδ, h⟩ := exists_fellNhd_rep_subset hσ hQ hy
    mem_nhds_iff.2 ⟨t, Q, δ, hQ, hδ, h⟩

/-- The basic neighbourhoods of a class can be formed with any representation unitarily equivalent
to its representative, in particular with any strongly continuous topologically irreducible unitary
representation of the class (`TauCeti.UnitaryDual.unitarilyEquivalent_rep_ofRep`). -/
theorem mem_nhds_iff_of_unitarilyEquivalent {σ : ContRepresentation ℂ G V}
    (h : (rep x).UnitarilyEquivalent σ) {U : Set (UnitaryDual G)} :
    U ∈ 𝓝 x ↔ ∃ (s : Finset V) (Q : Set G) (ε : ℝ),
      IsCompact Q ∧ 0 < ε ∧ fellNhd σ s Q ε ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨s, Q, ε, hQ, hε, hU⟩ ↦ Filter.mem_of_superset
    ((isOpen_fellNhd (h.continuous_apply (continuous_rep_apply x)) s hQ ε).mem_nhds
      (mem_fellNhd_of_unitarilyEquivalent h s Q hε)) hU⟩
  obtain ⟨s, Q, ε, hQ, hε, hU⟩ := mem_nhds_iff.1 hU
  obtain ⟨t, ht⟩ := h.exists_fellNhd_eq s Q ε
  exact ⟨t, Q, ε, hQ, hε, ht ▸ hU⟩

/-- A class lies in the closure of a set `S` of classes exactly when every basic neighbourhood of
it meets `S`. -/
theorem mem_closure_iff {S : Set (UnitaryDual G)} :
    x ∈ closure S ↔ ∀ (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ), IsCompact Q → 0 < ε →
      (fellNhd (rep x) s Q ε ∩ S).Nonempty := by
  simp only [mem_closure_iff_nhds_basis' (nhds_basis_fellNhd x), Prod.forall, and_imp]

/-- **Classes in a closure are weakly contained.** If a class `x` lies in the closure of the classes
of a family `(πᵢ)` of strongly continuous topologically irreducible unitary representations, then
the representative of `x` is weakly contained in the family. -/
theorem weaklyContainedInFamily_of_mem_closure {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {π : ∀ i, ContRepresentation ℂ G (H i)} (hπ : ∀ i, (π i).IsUnitary)
    (hc : ∀ i v, Continuous fun g ↦ π i g v) (hirr : ∀ i, (π i).IsTopologicallyIrreducible)
    (hx : x ∈ closure (Set.range fun i ↦ ofRep (π i) (hπ i) (hc i) (hirr i))) :
    (rep x).WeaklyContainedInFamily π := by
  refine weaklyContainedInFamily_def.2 fun v Q hQ ε hε ↦ ?_
  obtain ⟨_, hz, i, rfl⟩ := _root_.mem_closure_iff.1 hx _ (isOpen_fellNhd_rep x {v} hQ hε)
    (mem_fellNhd_rep_self {v} Q hε)
  obtain ⟨n, w, hw⟩ := (mem_fellNhd_ofRep_iff (hπ i) (hc i) (hirr i)).1 hz v
    (Finset.mem_singleton_self v)
  exact ⟨_, mem_diagonalCoeffSums_iff.2 ⟨n, fun j ↦ ⟨i, w j⟩, fun _ ↦ rfl⟩, hw⟩

/-- **Limits are weakly contained** (the easy half of Bekka–de la Harpe–Valette, Proposition F.2.2).
If the classes of a family `(πᵢ)` of strongly continuous topologically irreducible unitary
representations tend to `x` along `l`, the representative of `x` is weakly contained in the
subfamily indexed by any set of indices that is visited frequently along `l`. -/
theorem weaklyContainedInFamily_of_tendsto {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {π : ∀ i, ContRepresentation ℂ G (H i)} (hπ : ∀ i, (π i).IsUnitary)
    (hc : ∀ i v, Continuous fun g ↦ π i g v) (hirr : ∀ i, (π i).IsTopologicallyIrreducible)
    {l : Filter ι} (h : Tendsto (fun i ↦ ofRep (π i) (hπ i) (hc i) (hirr i)) l (𝓝 x)) {S : Set ι}
    (hS : ∃ᶠ i in l, i ∈ S) : (rep x).WeaklyContainedInFamily fun i : S ↦ π i :=
  weaklyContainedInFamily_of_mem_closure (fun i ↦ hπ i) (fun i ↦ hc i) (fun i ↦ hirr i) <|
    mem_closure_iff_nhds.2 fun _ hU ↦
      let ⟨i, hiU, hiS⟩ := ((h.eventually hU).and_frequently hS).exists
      ⟨_, hiU, ⟨i, hiS⟩, rfl⟩

/-- **Isolated points.** A class is isolated in the unitary dual exactly when some basic
neighbourhood of it contains no other class. -/
theorem isOpen_singleton_iff :
    IsOpen {x} ↔ ∃ (s : Finset (RepSpace G x)) (Q : Set G) (ε : ℝ),
      IsCompact Q ∧ 0 < ε ∧ fellNhd (rep x) s Q ε ⊆ {x} := by
  simp only [isOpen_iff_mem_nhds, Set.mem_singleton_iff, forall_eq]
  exact mem_nhds_iff

end UnitaryDual

end TauCeti

/-! ### The support of a representation -/

namespace ContRepresentation

open TauCeti TauCeti.UnitaryDual

variable {G V W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The **support** of a representation `π` in the unitary dual, `supp π`: the classes whose
representatives are weakly contained in `π`. -/
def dualSupport (π : ContRepresentation ℂ G V) : Set (UnitaryDual G) :=
  {x | (rep x).WeaklyContainedIn π}

variable {π : ContRepresentation ℂ G V} {x : UnitaryDual G}

@[simp]
theorem mem_dualSupport_iff : x ∈ π.dualSupport ↔ (rep x).WeaklyContainedIn π :=
  Iff.rfl

/-- **The support of a representation is closed** in the Fell topology. -/
theorem isClosed_dualSupport (π : ContRepresentation ℂ G V) : IsClosed π.dualSupport := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [mem_dualSupport_iff, weaklyContainedIn_iff_family,
    weaklyContainedInFamily_iff_mem_closureOnCompacts]
  intro v
  rw [← AddSubmonoid.closureOnCompacts_closureOnCompacts, AddSubmonoid.mem_closureOnCompacts,
    mem_closureOnCompacts_iff]
  intro Q hQ ε hε
  -- A class `y` of the support close to `x` approximates the coefficient of `v` by a finite sum of
  -- coefficients of `rep y`, each of which is approximable by sums of coefficients of `π`.
  obtain ⟨y, hyx, hy⟩ := _root_.mem_closure_iff.1 hx _ (isOpen_fellNhd_rep x {v} hQ hε)
    (mem_fellNhd_rep_self {v} Q hε)
  obtain ⟨n, w, hw⟩ := hyx v (Finset.mem_singleton_self v)
  refine ⟨∑ j, fun g ↦ ⟪w j, rep y g (w j)⟫_ℂ, sum_mem fun j _ ↦
    weaklyContainedInFamily_iff_mem_closureOnCompacts.1
      (weaklyContainedIn_iff_family.1 (mem_dualSupport_iff.1 hy)) (w j),
    fun g hg ↦ ?_⟩
  simpa only [dist_eq_norm, Finset.sum_apply] using hw g hg

/-- The support is monotone for weak containment. -/
theorem WeaklyContainedIn.dualSupport_subset {τ : ContRepresentation ℂ G W}
    (h : π.WeaklyContainedIn τ) : π.dualSupport ⊆ τ.dualSupport :=
  fun _ hx ↦ WeaklyContainedIn.trans hx h

/-- A strongly continuous topologically irreducible unitary representation `σ` has its class in the
support of `π` exactly when it is weakly contained in `π`. -/
theorem ofRep_mem_dualSupport_iff [SeparatelyContinuousMul G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : ContRepresentation ℂ G H} (hσ : σ.IsUnitary)
    (hc : ∀ v, Continuous fun g ↦ σ g v) (hirr : σ.IsTopologicallyIrreducible) :
    ofRep σ hσ hc hirr ∈ π.dualSupport ↔ σ.WeaklyContainedIn π :=
  (unitarilyEquivalent_rep_ofRep hσ hc hirr).weaklyContainedIn_iff (.refl π)

end ContRepresentation
