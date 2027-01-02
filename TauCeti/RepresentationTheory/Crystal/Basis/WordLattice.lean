/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSums
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination
import TauCeti.LinearAlgebra.Span.Independent
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# The lattice spanned by the words in a family of operators

Let `V` be a module over `K` with a family of `K`-linear operators `Fₖ`, and let `O → K` be a ring
map. For a vector `v ∈ V`, the `O`-submodule `wordLattice O F v` is spanned by the vectors
`F_(k₁) ⋯ F_(kₗ) v`; it is contained in every `O`-submodule that contains `v` and is stable under
every `Fₖ`, and when `O → K → V` is a scalar tower it is itself such a submodule. Kashiwara's
lattices `L(λ) ⊆ V(λ)` and `L(∞) ⊆ f` are of this form, for his lowering operators, the ring `O` of
rational functions regular at `q = 0` and the vectors `u_λ` and `1`.

Let `O → K → V` be a scalar tower. If `v` lies in one of a family of subspaces `P_μ` and each `Fₖ`
maps every `P_μ` into some `P_μ'`, then the lattice is the sum of its intersections with the `P_μ`,
one of the conditions in `TauCeti.IsCrystalBasis`. Suppose in addition that `O` is a ring and `V` an
additive group, that the weights `μ` form a cancellative commutative additive monoid, that the `P_μ`
are independent, and that `Fₖ` maps `P_μ` into `P_(μ + αₖ)`, where the `αₖ` are linearly independent
over a semiring of characteristic zero, for example `ℕ` or `ℤ`. Then the intersection with `P_μ` is
spanned by finitely many of the vectors `F_(k₁) ⋯ F_(kₗ) v`. If moreover `O` is a valuation ring and
`V` is torsion-free over `O`, then the lattice is free. This applies to `L(λ)`, where `αₖ` is the
negative of a simple root, and to `L(∞)`, where the weights are the multidegrees.

## Main definitions

* `TauCeti.wordLattice`: the `O`-span of the vectors `F_(k₁) ⋯ F_(kₗ) v`.

## Main results

* `TauCeti.mem_wordLattice_self`, `TauCeti.apply_mem_wordLattice`: the lattice contains `v`, and
  it is stable under the operators when `O → K → V` is a scalar tower.
* `TauCeti.wordLattice_le`: it is contained in every `O`-submodule with these two properties.
* `TauCeti.map₂_wordLattice_le_iff`: for a bilinear map `f`, the span of the `f u x` with `u ∈ L`
  and `x` in the lattice is contained in `S` if and only if all `f u (F_(k₁) ⋯ F_(kₗ) v)` with
  `u ∈ L` lie in `S`.
* `TauCeti.wordLattice_le_iSup_inf`: it is the sum of its intersections with the `P_μ`, if `v` lies
  in one of them, each `Fₖ` maps every `P_μ` into some `P_μ'`, and `O → K → V` is a scalar tower.
* `TauCeti.wordLattice_inf_eq_span`: the intersection with `P_μ` is spanned by the words of weight
  `μ`, if in addition `O` is a ring, `V` is an additive group, the `P_μ` are independent, and the
  operators are homogeneous for weights in a commutative additive monoid.
* `TauCeti.fg_wordLattice_inf`: this intersection is finitely generated, if in addition the weight
  monoid is cancellative and the degrees of the operators are linearly independent over a semiring
  of characteristic zero.
* `TauCeti.free_wordLattice`: under all these hypotheses the lattice is free, if `O` is a valuation
  ring and `V` is torsion-free over `O`.
* `TauCeti.map_wordLattice`: a `K`-linear map `V → V'` intertwining two families of operators
  carries one lattice to the other, if `O → K → V` and `O → K → V'` are scalar towers.
  `TauCeti.map_iSup_wordLattice` is the same for a sum of lattices for one family of operators.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (3.3.1).
* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §§4.4, 8.1.
-/

public section

open Module

namespace TauCeti

variable {κ K O V : Type*} [Semiring O] [Semiring K] [AddCommMonoid V] [Module K V] [Module O V]

variable (O) in
/-- The `O`-submodule spanned by the vectors `F_(k₁) ⋯ F_(kₗ) v` for all words `k₁ ⋯ kₗ`. It is
contained in every `O`-submodule containing `v` and stable under every `Fₖ`
(`TauCeti.wordLattice_le`), and it is itself such a submodule when `IsScalarTower O K V` holds
(`TauCeti.mem_wordLattice_self`, `TauCeti.apply_mem_wordLattice`). -/
def wordLattice (F : κ → End K V) (v : V) : Submodule O V :=
  Submodule.span O (Set.range fun w : List κ => (w.map F).prod v)

variable {F : κ → End K V} {v : V}

theorem wordLattice_def (F : κ → End K V) (v : V) :
    wordLattice O F v = Submodule.span O (Set.range fun w : List κ => (w.map F).prod v) := (rfl)

theorem list_prod_apply_mem_wordLattice (w : List κ) : (w.map F).prod v ∈ wordLattice O F v :=
  Submodule.subset_span ⟨w, rfl⟩

@[simp]
theorem mem_wordLattice_self : v ∈ wordLattice O F v := by
  simpa using list_prod_apply_mem_wordLattice (O := O) (F := F) (v := v) []

/-- `wordLattice O F v` is contained in an `O`-submodule if and only if every `F_(k₁) ⋯ F_(kₗ) v`
lies in it. -/
theorem wordLattice_le_iff {N : Submodule O V} :
    wordLattice O F v ≤ N ↔ ∀ w : List κ, (w.map F).prod v ∈ N := by
  simp only [wordLattice_def, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- `wordLattice O F v` is contained in every `O`-submodule which contains `v` and is stable under
every `Fₖ`. -/
theorem wordLattice_le {N : Submodule O V} (hv : v ∈ N) (hN : ∀ k, ∀ x ∈ N, F k x ∈ N) :
    wordLattice O F v ≤ N := by
  refine wordLattice_le_iff.2 fun w => ?_
  induction w with
  | nil => simpa using hv
  | cons k w ih => simpa using hN k _ ih

/-- The image of `L` and `wordLattice O F v` under a bilinear map `f` is contained in an
`O`-submodule if and only if every `f u (F_(k₁) ⋯ F_(kₗ) v)` with `u ∈ L` lies in it. -/
theorem map₂_wordLattice_le_iff {O U W : Type*} [CommSemiring O] [Module O V] [AddCommMonoid U]
    [Module O U] [AddCommMonoid W] [Module O W] {f : U →ₗ[O] V →ₗ[O] W} {L : Submodule O U}
    {S : Submodule O W} :
    Submodule.map₂ f L (wordLattice O F v) ≤ S ↔
      ∀ u ∈ L, ∀ w : List κ, f u ((w.map F).prod v) ∈ S := by
  refine ⟨fun h u hu w => h (Submodule.apply_mem_map₂ f hu (list_prod_apply_mem_wordLattice w)),
    fun h => Submodule.map₂_le.2 fun u hu x hx => ?_⟩
  have hS : wordLattice O F v ≤ S.comap (f u) :=
    wordLattice_le_iff.2 fun w => Submodule.mem_comap.2 (h u hu w)
  exact Submodule.mem_comap.1 (hS hx)

/-- If `v ∈ P μ` and every `Fₖ` maps each `P μ` into some `P μ'`, then every vector
`F_(k₁) ⋯ F_(kₗ) v` lies in some `P μ'`. -/
theorem exists_list_prod_apply_mem {X : Type*} {P : X → Submodule K V} {μ : X} (hv : v ∈ P μ)
    (hF : ∀ k μ, ∃ μ', ∀ x ∈ P μ, F k x ∈ P μ') (w : List κ) :
    ∃ μ', (w.map F).prod v ∈ P μ' := by
  induction w with
  | nil => exact ⟨μ, by simpa using hv⟩
  | cons k w ih =>
    obtain ⟨μ₁, h₁⟩ := ih
    obtain ⟨μ₂, h₂⟩ := hF k μ₁
    exact ⟨μ₂, by simpa using h₂ _ h₁⟩

section Tower

variable [SMul O K] [IsScalarTower O K V]

/-- Let `O → K → V` be a scalar tower. If `v ∈ P μ` and every `Fₖ` maps each `P μ` into some
`P μ'`, then `wordLattice O F v` is the sum of its intersections with the `P μ`. -/
theorem wordLattice_le_iSup_inf {X : Type*} {P : X → Submodule K V} {μ : X} (hv : v ∈ P μ)
    (hF : ∀ k μ, ∃ μ', ∀ x ∈ P μ, F k x ∈ P μ') :
    wordLattice O F v ≤ ⨆ μ, wordLattice O F v ⊓ (P μ).restrictScalars O := by
  refine wordLattice_le_iff.2 fun w => ?_
  obtain ⟨μ', hμ'⟩ := exists_list_prod_apply_mem hv hF w
  exact Submodule.mem_iSup_of_mem μ' ⟨list_prod_apply_mem_wordLattice w, hμ'⟩

/-- The lattice is stable under every `Fₖ` when `O → K → V` is a scalar tower. -/
theorem apply_mem_wordLattice (k : κ) {x : V} (hx : x ∈ wordLattice O F v) :
    F k x ∈ wordLattice O F v := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    simpa using list_prod_apply_mem_wordLattice (O := O) (F := F) (v := v) (k :: w)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

/-- Let `O → K → V` and `O → K → V'` be scalar towers. A `K`-linear map `g : V → V'` with
`g ∘ Fₖ = F'ₖ ∘ g` for every `k` carries `wordLattice O F v` onto `wordLattice O F' (g v)`. -/
theorem map_wordLattice {V' : Type*} [AddCommMonoid V'] [Module K V'] [Module O V']
    [IsScalarTower O K V'] {F' : κ → End K V'} (g : V →ₗ[K] V')
    (hg : ∀ k x, g (F k x) = F' k (g x)) :
    (wordLattice O F v).map (g.restrictScalars O) = wordLattice O F' (g v) := by
  have hw (w : List κ) : g ((w.map F).prod v) = (w.map F').prod (g v) := by
    induction w with
    | nil => simp
    | cons k w ih => simp [hg, ih]
  rw [wordLattice_def, wordLattice_def, Submodule.map_span, ← Set.range_comp]
  exact congrArg _ (Set.ext fun x => by simp [hw])

/-- In the situation of `TauCeti.map_wordLattice`, the map `g` carries the sum of the lattices
`wordLattice O F (x j)` for `j ∈ s` onto the sum of the `wordLattice O F' (g (x j))`. -/
theorem map_iSup_wordLattice {V' J : Type*} [AddCommMonoid V'] [Module K V'] [Module O V']
    [IsScalarTower O K V'] {F' : κ → End K V'} (g : V →ₗ[K] V')
    (hg : ∀ k x, g (F k x) = F' k (g x)) (s : Set J) (x : J → V) :
    (⨆ j ∈ s, wordLattice O F (x j)).map (g.restrictScalars O) =
      ⨆ j ∈ s, wordLattice O F' (g (x j)) := by
  simp only [Submodule.map_iSup, map_wordLattice g hg]

end Tower

section Weight

variable {κ X K O V : Type*} [Semiring K] [AddCommGroup V] [Module K V] {F : κ → End K V} {v : V}
  {P : X → Submodule K V} {α : κ → X} {μ₀ : X}

section Pieces

variable [Ring O] [Module O V] [SMul O K] [IsScalarTower O K V]

/-- **The weight pieces of the lattice.** Let `O` be a ring, `V` an additive group and `O → K → V` a
scalar tower. Let the weights `μ` form a commutative additive monoid, let the `P μ` be independent,
let `v ∈ P μ₀`, and let `Fₖ` map `P μ` into `P (μ + αₖ)` for all `k` and `μ`. Then the intersection
of `wordLattice O F v` with `P μ` is spanned by the `F_(k₁) ⋯ F_(kₗ) v` with
`μ₀ + α_(k₁) + ⋯ + α_(kₗ) = μ`. -/
theorem wordLattice_inf_eq_span [AddCommMonoid X] (hP : iSupIndep P)
    (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀) (μ : X) :
    wordLattice O F v ⊓ (P μ).restrictScalars O =
      Submodule.span O ((fun w : List κ => (w.map F).prod v) '' {w | μ₀ + (w.map α).sum = μ}) := by
  have := AddSubmonoidClass.nsmulMemClass (S := Submodule K V)
  have hw (w : List κ) : (w.map F).prod.IsHomogeneous P P (w.map α).sum :=
    LinearMap.mem_homogeneousSubmodule.1 (SetLike.list_prod_map_mem_graded
      (A := LinearMap.homogeneousSubmodule (S := ℕ) P P) w α F
        fun k _ => LinearMap.mem_homogeneousSubmodule.2 (hF k))
  rw [wordLattice_def]
  exact ((Submodule.iSupIndep_restrictScalars_iff O).2 hP).span_range_inf_eq
    (fun w => (hw w).map_mem hv) μ

variable {S : Type*} [Semiring S] [CharZero S] [AddCommMonoid X] [IsLeftCancelAdd X]
  [Module S X] (hP : iSupIndep P) (hα : LinearIndependent S α)
  (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀)
include hP hα hF hv

/-- In the situation of `TauCeti.wordLattice_inf_eq_span`, if the weights form a cancellative
commutative additive monoid and the `αₖ` are linearly independent over a semiring of characteristic
zero, then the weight pieces of the lattice are finitely generated. -/
theorem fg_wordLattice_inf (μ : X) : (wordLattice O F v ⊓ (P μ).restrictScalars O).FG := by
  rw [wordLattice_inf_eq_span hP hF hv]
  have := AddCommMagma.IsLeftCancelAdd.toIsCancelAdd X
  refine Submodule.fg_span (Set.Finite.image _ ?_)
  simpa only [Set.mem_singleton_iff] using
    hα.finite_setOf_add_sum_map_mem (Set.finite_singleton μ) μ₀

/-- In the situation of `TauCeti.wordLattice_inf_eq_span`, if the weights form a cancellative
commutative additive monoid and the `αₖ` are linearly independent over a semiring of characteristic
zero, then the piece of the lattice in the weight of `v` is spanned by `v`. -/
theorem wordLattice_inf_eq_span_singleton :
    wordLattice O F v ⊓ (P μ₀).restrictScalars O = Submodule.span O {v} := by
  have hw : {w : List κ | μ₀ + (w.map α).sum = μ₀} = {[]} := by
    ext w
    simpa using hα.sum_map_eq_sum_map_iff (l₁ := w) (l₂ := [])
  rw [wordLattice_inf_eq_span hP hF hv, hw]
  simp

end Pieces

/-- **The lattice is free.** Let `O` be a valuation ring over which the additive group `V` is
torsion-free, and let `O → K → V` be a scalar tower. Let the weights `μ` form a cancellative
commutative additive monoid, let the `P μ` be independent, let `v ∈ P μ₀`, and let `Fₖ` map `P μ`
into `P (μ + αₖ)` for all `k` and `μ`, where the `αₖ` are linearly independent over a semiring of
characteristic zero. Then `wordLattice O F v` is free over `O`. -/
theorem free_wordLattice [CommRing O] [IsDomain O] [ValuationRing O] [Module O V] [SMul O K]
    [IsScalarTower O K V] [Module.IsTorsionFree O V] {S : Type*} [Semiring S] [CharZero S]
    [AddCommMonoid X] [IsLeftCancelAdd X] [Module S X] (hP : iSupIndep P)
    (hα : LinearIndependent S α) (hF : ∀ k, (F k).IsHomogeneous P P (α k)) (hv : v ∈ P μ₀) :
    Module.Free O (wordLattice O F v) := by
  have (μ : X) : Module.Free O ↥(wordLattice O F v ⊓ (P μ).restrictScalars O) :=
    Submodule.free_of_fg_of_valuationRing (fg_wordLattice_inf hP hα hF hv μ)
  have hfree := (((Submodule.iSupIndep_restrictScalars_iff O).2 hP).mono
    fun μ => (inf_le_right : wordLattice O F v ⊓ _ ≤ _)).free_iSup
  rwa [le_antisymm (iSup_le fun _ => inf_le_left)
    (wordLattice_le_iSup_inf hv fun k μ => ⟨μ + α k, fun _ hx => (hF k).map_mem hx⟩)] at hfree

end Weight

end TauCeti
