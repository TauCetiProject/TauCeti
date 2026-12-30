/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination
import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.Order.SupIndep
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.LocalRing.Module

/-!
# The classes of the words in a family of operators modulo the maximal ideal

Let `V` be an additive group that is a module over `K` and over a commutative local ring `O` with
maximal ideal `𝔪`. Let `Fₖ` be a family of `K`-linear operators on `V`, let `v ∈ V`, and let `L` be
an `O`-submodule of `V`. This file studies the set of the nonzero classes in `L / 𝔪 L` of the
vectors `F_(k₁) ⋯ F_(kₗ) v` that lie in `L`. If `L` is Kashiwara's lattice `L(λ)` or `L(∞)`, the
`Fₖ` are his lowering operators and `v` is `u_λ` or `1`, then this is his set `B(λ)` or `B(∞)`.

Suppose that `K`-linear endomorphisms of `V` respect the scalars in `O`, which is the case if
`O → K → V` is a scalar tower. If `L` is stable under the `Fₖ`, then each `Fₖ` maps each of these
classes to zero or to one of them. For `L = wordLattice O F v` the classes span `L / 𝔪 L`. That they
are linearly independent, and that they are permuted up to zero by the raising operators, is a deep
theorem for `L(λ)` and `L(∞)`, which is not proved here. If `L = wordLattice O F v` has a crystal
basis that contains `v`, then these classes are the classes of its members.

## Main definitions

* `TauCeti.wordResidueClasses`: the nonzero classes of the vectors `F_(k₁) ⋯ F_(kₗ) v` in `L / 𝔪 L`.

## Main results

* `TauCeti.mk_apply_mem_wordResidueClasses`: the operators `Fₖ` map the set to itself, up to zero,
  if `L` is stable under them and `K`-linear endomorphisms of `V` respect the scalars in `O`.
* `TauCeti.span_wordResidueClasses`: the classes span `L / 𝔪 L` for `L = wordLattice O F v`.
* `TauCeti.mk_self_mem_wordResidueClasses`: for `L = wordLattice O F v`, the class of `v` is one of
  them, if `O → K → V` is a scalar tower, `v ≠ 0` lies in a member of an independent family of
  submodules indexed by a cancellative commutative additive monoid of weights, and the operators are
  homogeneous for this family, with degrees linearly independent over a semiring of characteristic
  zero.
* `TauCeti.IsCrystalBasis.wordResidueClasses_eq_range_residueBasis`: for `L = wordLattice O F v`,
  the comparison with a crystal basis that contains `v`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (3.3.2).
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §§4.4, 8.1.
-/

public section

open _root_.Module IsLocalRing

namespace TauCeti

variable {κ K O V : Type*} [Semiring K] [AddCommGroup V] [Module K V] [CommRing O] [IsLocalRing O]
  [Module O V] {F : κ → End K V} {v : V} {L : Submodule O V}

variable (F v L) in
/-- The nonzero classes in `L / 𝔪 L` of those vectors `F_(k₁) ⋯ F_(kₗ) v` that lie in the
`O`-submodule `L` of `V`, where `𝔪` is the maximal ideal of `O`. -/
def wordResidueClasses : Set (L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) :=
  {b | b ≠ 0 ∧ ∃ (w : List κ) (h : (w.map F).prod v ∈ L), Submodule.Quotient.mk ⟨_, h⟩ = b}

theorem mem_wordResidueClasses {b : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)} :
    b ∈ wordResidueClasses F v L ↔
      b ≠ 0 ∧ ∃ (w : List κ) (h : (w.map F).prod v ∈ L), Submodule.Quotient.mk ⟨_, h⟩ = b :=
  Iff.rfl

@[simp]
theorem zero_notMem_wordResidueClasses : 0 ∉ wordResidueClasses F v L := fun h =>
  (mem_wordResidueClasses.1 h).1 rfl

/-- The class of `x ∈ L` is one of the `wordResidueClasses` if and only if `x ∉ 𝔪 L` and `x` is
congruent modulo `𝔪 L` to some `F_(k₁) ⋯ F_(kₗ) v` that lies in `L`. -/
theorem mk_mem_wordResidueClasses {x : V} (hx : x ∈ L) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
        wordResidueClasses F v L ↔
      x ∉ maximalIdeal O • L ∧
        ∃ w : List κ, (w.map F).prod v ∈ L ∧ (w.map F).prod v - x ∈ maximalIdeal O • L := by
  simp [mem_wordResidueClasses, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.eq,
    Submodule.mem_smul_top_iff]

/-- Let `K`-linear endomorphisms of `V` respect the scalars in `O`, which is the case if `O → K → V`
is a scalar tower, and let `L` be stable under the `Fₖ`. If the class of `x ∈ L` is one of the
`wordResidueClasses`, then so is that of `Fₖ x`, unless `Fₖ x ∈ 𝔪 L`. -/
theorem mk_apply_mem_wordResidueClasses [LinearMap.CompatibleSMul V V O K]
    (hL : ∀ k, ∀ x ∈ L, F k x ∈ L) (k : κ) {x : V} (hx : x ∈ L)
    (h : (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L) (hk : F k x ∉ maximalIdeal O • L) :
    (Submodule.Quotient.mk ⟨F k x, hL k x hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L := by
  obtain ⟨-, w, hw, hwx⟩ := (mk_mem_wordResidueClasses hx).1 h
  refine (mk_mem_wordResidueClasses _).2 ⟨hk, k :: w, ?_, ?_⟩
  · simpa using hL k _ hw
  · simpa using Submodule.map_mem_smul (hL k) hwx

/-- The nonzero classes of the `F_(k₁) ⋯ F_(kₗ) v` span `L / 𝔪 L` for `L = wordLattice O F v`. -/
theorem span_wordResidueClasses (hL : L = wordLattice O F v) :
    Submodule.span (O ⧸ maximalIdeal O) (wordResidueClasses F v L) = ⊤ := by
  subst hL
  have hset : wordResidueClasses F v (wordLattice O F v) =
      Set.range (fun w : List κ => Submodule.Quotient.mk
        ⟨(w.map F).prod v, list_prod_apply_mem_wordLattice w⟩) \ {0} := by
    ext b
    simp only [mem_wordResidueClasses, list_prod_apply_mem_wordLattice, exists_true_left,
      Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, and_comm]
  rw [hset, Submodule.span_sdiff_singleton_zero, ← top_le_iff,
    Submodule.top_le_span_mk_smul_top_iff list_prod_apply_mem_wordLattice, ← wordLattice_def]
  exact le_sup_left

/-- A nonzero word class represented in weight `μ` comes from a word of weight `μ`.
No independence of the word classes is needed. -/
theorem mk_mem_wordResidueClasses_iff_of_mem {X : Type*} [AddCommMonoid X]
    [SMul O K] [IsScalarTower O K V] {P : X → Submodule K V} {α : κ → X} {μ₀ μ : X}
    (hP : iSupIndep P) (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀)
    (hL : L = wordLattice O F v) {x : V} (hx : x ∈ L) (hxμ : x ∈ P μ) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L ↔ x ∉ maximalIdeal O • L ∧
        ∃ w : List κ, μ₀ + (w.map α).sum = μ ∧ (w.map F).prod v - x ∈ maximalIdeal O • L := by
  subst hL
  rw [mk_mem_wordResidueClasses]
  refine and_congr_right fun hx0 => ⟨?_, fun ⟨w, _, hw⟩ =>
    ⟨w, list_prod_apply_mem_wordLattice w, hw⟩⟩
  rintro ⟨w, -, hw⟩
  refine ⟨w, ?_, hw⟩
  let N := maximalIdeal O • wordLattice O F v
  have hind := ((Submodule.iSupIndep_restrictScalars_iff O).2 hP).map_of_ker_inf_iSup_le N.mkQ
    (by
      rw [Submodule.ker_mkQ]
      refine inf_le_left.trans ((Submodule.smul_mono le_rfl
        (wordLattice_le_iSup_inf (F := F) hv fun k ν =>
          ⟨ν + α k, fun _ hy => (hF k).map_mem hy⟩)).trans ?_)
      rw [Submodule.smul_iSup]
      exact iSup_mono fun _ => le_inf (Submodule.smul_mono le_rfl inf_le_left)
        (Submodule.smul_le_right.trans inf_le_right))
  have hwμ : (w.map F).prod v ∈ wordLattice O F v ⊓
      (P (μ₀ + (w.map α).sum)).restrictScalars O := by
    rw [wordLattice_inf_eq_span hP hF hv]
    exact Submodule.subset_span ⟨w, rfl, rfl⟩
  by_contra hne
  exact hx0 ((Submodule.Quotient.mk_eq_zero N).1 (Submodule.disjoint_def.1
    (hind.pairwiseDisjoint hne) (N.mkQ x)
    ⟨_, hwμ.2, (Submodule.Quotient.eq N).2 hw⟩ ⟨x, hxμ, rfl⟩))

/-- If only one word has weight `μ`, the corresponding weight piece of the word classes
consists of its class if the word acts nontrivially, and is empty otherwise. This applies
both to the empty word and to the strings in one simple root direction. -/
theorem mk_mem_wordResidueClasses_iff_of_unique_word {X : Type*} [AddCommMonoid X]
    [SMul O K] [IsScalarTower O K V] {P : X → Submodule K V} {α : κ → X} {μ₀ μ : X}
    (hP : iSupIndep P) (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀)
    (hL : L = wordLattice O F v) {w : List κ}
    (hw : ∀ l : List κ, μ₀ + (l.map α).sum = μ ↔ l = w)
    {x : V} (hx : x ∈ L) (hxμ : x ∈ P μ) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L ↔ (w.map F).prod v ≠ 0 ∧
        (w.map F).prod v - x ∈ maximalIdeal O • L := by
  rw [mk_mem_wordResidueClasses_iff_of_mem hP hF hv hL hx hxμ]
  simp only [hw, exists_eq_left]
  refine and_congr_left fun hwx => ⟨fun hx0 hz => hx0 (by simpa [hz] using hwx), ?_⟩
  intro hw0 hx0
  subst hL
  let M := wordLattice O F v
  let Q := fun ν => (P ν).restrictScalars O
  have hQ : iSupIndep Q := (Submodule.iSupIndep_restrictScalars_iff O).2 hP
  have hle : maximalIdeal O • M ≤ ⨆ ν, maximalIdeal O • (M ⊓ Q ν) := by
    rw [← Submodule.smul_iSup]
    exact Submodule.smul_mono le_rfl
      (wordLattice_le_iSup_inf hv fun k ν => ⟨ν + α k, fun _ hy => (hF k).map_mem hy⟩)
  have hpiece := hQ.iSup_inf_eq_of_le (fun ν => Submodule.smul_le_right.trans inf_le_right :
    ∀ ν, maximalIdeal O • (M ⊓ Q ν) ≤ Q ν) μ
  have heq : M ⊓ Q μ = Submodule.span O {(w.map F).prod v} := by
    simp only [M, Q, wordLattice_inf_eq_span hP hF hv, hw, Set.ofPred_eq_eq_singleton,
      Set.image_singleton]
  rw [heq] at hpiece
  obtain ⟨y, rfl, hy⟩ := Submodule.exists_mem_notMem_maximalIdeal_smul_span
    (Submodule.fg_span_singleton (R := O) _) (Submodule.span_singleton_eq_bot.not.2 hw0)
  exact hy (hpiece.le ⟨hle (by simpa using add_mem hwx hx0),
    (heq.ge (Submodule.mem_span_singleton_self _)).2⟩)

section Independent

variable {S X : Type*} [Semiring S] [CharZero S] [AddCommMonoid X] [IsLeftCancelAdd X]
  [Module S X] [SMul O K] [IsScalarTower O K V] {P : X → Submodule K V} {α : κ → X} {μ₀ : X}
  (hP : iSupIndep P) (hα : LinearIndependent S α)
  (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀)

include hP hα hF hv

/-- With independent shifts, the only word class of the starting weight is the class
of the starting vector, provided that vector is nonzero. -/
theorem mk_mem_wordResidueClasses_iff_of_mem_self (hv0 : v ≠ 0) (hL : L = wordLattice O F v)
    {x : V} (hx : x ∈ L) (hxμ : x ∈ P μ₀) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L ↔
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) =
      Submodule.Quotient.mk ⟨v, hL.ge mem_wordLattice_self⟩ := by
  have hw (l : List κ) : μ₀ + (l.map α).sum = μ₀ ↔ l = [] := by
    simpa using hα.sum_map_eq_sum_map_iff (l₁ := l) (l₂ := [])
  rw [mk_mem_wordResidueClasses_iff_of_unique_word hP hF hv hL hw hx hxμ,
    eq_comm, Submodule.Quotient.eq, Submodule.mem_smul_top_iff]
  simp [hv0]

/-- For independent shifts and a string `uₙ = Fᵢⁿ v`, the word classes in weight
`μ₀ + n αᵢ` consist of the class of `uₙ` if `uₙ ≠ 0`, and are empty if `uₙ = 0`. -/
theorem mk_mem_wordResidueClasses_iff_of_mem_add_nsmul (hL : L = wordLattice O F v)
    (i : κ) {u : ℕ → V} (h₀ : u 0 = v) (hs : ∀ m, F i (u m) = u (m + 1))
    (n : ℕ) {x : V} (hx : x ∈ L) (hxμ : x ∈ P (μ₀ + n • α i)) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈
      wordResidueClasses F v L ↔ u n ≠ 0 ∧ u n - x ∈ maximalIdeal O • L := by
  have hw (l : List κ) : μ₀ + (l.map α).sum = μ₀ + n • α i ↔ l = List.replicate n i := by
    rw [add_right_inj, hα.sum_map_eq_nsmul_iff]
  have he (m : ℕ) : ((List.replicate m i).map F).prod v = u m := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      rw [List.replicate_succ, List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hs]
  rw [mk_mem_wordResidueClasses_iff_of_unique_word hP hF hv hL hw hx hxμ, he]

/-- Let `O → K → V` be a scalar tower, and let the weights `μ` form a cancellative commutative
additive monoid. Let the `P μ` be independent, let `v ∈ P μ₀` be nonzero, and let `Fₖ` map `P μ`
into `P (μ + αₖ)` for all `k` and `μ`, where the `αₖ` are linearly independent over a semiring of
characteristic zero. Then the class of `v` is one of the `wordResidueClasses` of
`L = wordLattice O F v`. -/
theorem mk_self_mem_wordResidueClasses
    (hv0 : v ≠ 0) (hL : L = wordLattice O F v) :
    (Submodule.Quotient.mk ⟨v, hL.ge mem_wordLattice_self⟩ :
      L ⧸ (maximalIdeal O • ⊤ : Submodule O L)) ∈ wordResidueClasses F v L :=
  (mk_mem_wordResidueClasses_iff_of_mem_self hP hα hF hv hv0 hL _ hv).2 rfl

end Independent

/-- If `(L, B)` is a crystal basis for the lowering operators `Fₖ`, `L = wordLattice O F v` and
`v ∈ B`, then the `wordResidueClasses` are the classes of the members of `B`. -/
theorem IsCrystalBasis.wordResidueClasses_eq_range_residueBasis {κ X K O V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V]
    [IsScalarTower O K V] {F E : κ → End K V} {P : X → Submodule K V} {v : V}
    {L : Submodule O V} {B : Set V} (h : IsCrystalBasis F E P L B) (hv : v ∈ B)
    (hL : L = wordLattice O F v) :
    wordResidueClasses F v L = Set.range h.residueBasis := by
  refine (eq_of_linearIndepOn_id_of_span_subtype
    h.residueBasis.linearIndependent.linearIndepOn_id ?_ ?_).symm
  · intro b hb
    obtain ⟨hb, w, hw, rfl⟩ := mem_wordResidueClasses.1 hb
    obtain hz | ⟨b, hbB, hwb⟩ := h.list_prod_F_mem_or_exists hv w
    · exact absurd ((Submodule.Quotient.mk_eq_zero _).2
        ((Submodule.mem_smul_top_iff _ _ _).2 hz)) hb
    · refine ⟨⟨b, hbB⟩, ?_⟩
      rw [h.residueBasis_apply, eq_comm, Submodule.Quotient.eq, Submodule.mem_smul_top_iff]
      exact hwb
  · exact fun _ _ => (span_wordResidueClasses hL).symm ▸ Submodule.mem_top

end TauCeti
