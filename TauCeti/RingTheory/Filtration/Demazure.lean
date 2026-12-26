/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Grassmannian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.Filtration.AssociatedGraded
public import TauCeti.RingTheory.Filtration.ReducedSubquotient
public import TauCeti.RingTheory.Grassmannian.SMulTop
import Mathlib.Data.Nat.Count
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Combinatorics.Enumerative.GaleRyser
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Spectrum.Prime.Rank.Surjective

/-!
# Demazure filtrations of torsion modules

Let `A` be a commutative ring with an ideal `I`, let `M` be an `A`-module, and let
`μ : ι → ℕ` be a finite family of natural numbers, a *type*. Its column lengths are
`#{j | i < μ j}`, the number of parts exceeding `i`. A *Demazure filtration of type `μ`* on `M` is
a decreasing chain of submodules
`M = N 0 ⊇ N 1 ⊇ ⋯ ⊇ N i = 0` (for `i` at least every part of `μ`)
with `I • N i ≤ N (i + 1)`, whose graded pieces `N i ⧸ N (i + 1)` are finite locally free over
`A ⧸ I` of the column ranks `#{j | i < μ j}`. Since `I` kills each graded piece, local freeness is
stated for its base change `(A ⧸ I) ⊗[A] (N i ⧸ N (i + 1))`, which is the graded piece itself.

For the Witt vectors `A = W(R)` of a perfect ring `R`, the ideal `I = (p)` and an isogeny cokernel
`M = W(R)ⁿ ⧸ Λ`, these filtrations are the points of the Demazure resolution of the bounded Witt
vector affine Grassmannian of Bhatt and Scholze: the resolution classifies a lattice together
with such a filtration of its quotient, and maps onto the locus of quotient type `≤ μ`.

Over an arbitrary base, a Demazure filtration is built one step at a time; this is the pointwise
form of the description of the resolution as an iterated Grassmannian bundle. Its first step
`N 1` contains `I • M`, and `M ⧸ N 1` is a quotient of `M ⧸ I • M` which is finite locally free of
rank `#{j | 0 < μ j}` over `A ⧸ I`, a point of Mathlib's Grassmannian `Module.Grassmannian`
(`Ideal.DemazureFiltration.toGrassmannian`). The remaining steps form a Demazure filtration of
the shifted type `μ - 1`, with parts `μ j - 1`, on `N 1` (`Ideal.DemazureFiltration.tail`).
Conversely, a point `x` of that Grassmannian and a Demazure filtration of type `μ - 1` on the
kernel `x.comapMkQ` of `M → (M ⧸ I • M) ⧸ x` assemble into a Demazure filtration of type `μ`
(`Ideal.DemazureFiltration.cons`). So the filtrations of type `μ` are the points `x` of the
Grassmannian of rank-`#{j | 0 < μ j}` quotients of `M ⧸ I • M` together with a filtration of type
`μ - 1` on `x.comapMkQ` (`Ideal.DemazureFiltration.equivSigma`). Each step removes one column of
`μ`, and a filtration of type zero lives only on the zero module.

At a geometric point the base is a field, and this file shows which modules carry a Demazure
filtration of type `μ`, and that the filtration is determined by its type whenever the module has
exact type `μ`. More precisely:

* For a maximal ideal `I`, the graded pieces have length `#{j | i < μ j}` over `A`, so
  `M ⧸ N i` has length `∑ j, min i (μ j)` and `M` has length `∑ j, μ j`. Since always
  `I ^ i • ⊤ ≤ N i`, the filtration is the `I`-adic one at every `i` where `M ⧸ I ^ i • ⊤` has the
  same length `∑ j, min i (μ j)`.
* Over a discrete valuation ring `A` with maximal ideal `𝔪` and `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j`, the
  `𝔪`-adic filtration `𝔪 ^ i • ⊤` is a Demazure filtration of type `μ`, and it is the only one.
  This is the statement that the Demazure resolution is an isomorphism over the locus of exact
  type, at geometric points.
* Over a discrete valuation ring, `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` carries a Demazure filtration of type
  `μ` exactly when `μ` and `ν` have the same total and `∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for
  every `k`, that is, when the type `ν` of `M` is at most `μ` in the dominance order of partitions.
  This is the statement that the Demazure resolution maps onto the locus of type `≤ μ`, at
  geometric points. The inequalities come from `𝔪 ^ k M ≤ N k`. Conversely, a `0`-`1` matrix with
  rows `S l` of sizes `ν l` and columns of sizes `#{j | i < μ j}`, which exists by the Gale–Ryser
  theorem (`TauCeti.exists_finset_card_eq_card_filter_mem`), gives the filtration
  `N i = ∏ l, 𝔪 ^ #{a ∈ S l | a < i} (A ⧸ 𝔪 ^ ν l)`.

Over an arbitrary base, two Demazure filtrations of the same type with `G.N i ≤ F.N i` at every
step are equal: at each step the quotient map between the graded pieces is a surjection of finite
locally free `A ⧸ I`-modules of the same rank, hence an isomorphism. Every Demazure filtration
contains the `I`-adic one, `I ^ i • ⊤ ≤ N i`. So when `M` has exact type `μ` over the whole base,
meaning that its `I`-adic filtration is itself a Demazure filtration of type `μ`
(`Ideal.DemazureFiltration.ofStableFiltration`), that is the only Demazure filtration of type `μ`
on `M` (`Ideal.DemazureFiltration.uniqueOfForallNEqPowSmulTop`). This is the pointwise content of
the Demazure resolution being an isomorphism over the locus of exact type: the representing scheme
and the resolution morphism are not formalized here.

In general, if `M` has a lower type a Demazure filtration of type `μ` need not be unique: the
first step chooses a quotient of `M ⧸ I • M` of the prescribed rank, rather than `M ⧸ I • M`
itself.

## Main definitions

* `Ideal.DemazureFiltration I μ M`: the Demazure filtrations of type `μ` on `M`.
* `Ideal.DemazureFiltration.toGrassmannian`: the first step of a Demazure filtration, a point of
  the Grassmannian of quotients of `M ⧸ I • M` of rank `#{j | 0 < μ j}`.
* `Ideal.DemazureFiltration.tail`: the remaining steps, a Demazure filtration of type `μ - 1` on
  `N 1`.
* `Ideal.DemazureFiltration.cons`: the Demazure filtration of type `μ` with a prescribed first step
  and a prescribed filtration of type `μ - 1` on its kernel.
* `Ideal.DemazureFiltration.fiberEquiv`: the filtrations with first step `x` are the filtrations of
  type `μ - 1` on `x.comapMkQ`.
* `Ideal.DemazureFiltration.equivSigma`: Demazure filtrations of type `μ` as pairs of a
  Grassmannian point and a filtration of type `μ - 1` on its kernel.
* `Ideal.DemazureFiltration.congr`: transport along an equality of ideals and a linear equivalence
  of modules.
* `Ideal.DemazureFiltration.ofStableFiltration`: the `I`-adic filtration of a module of exact type
  `μ` over an arbitrary base, whose `I`-adic graded pieces are finite locally free over `A ⧸ I` of
  the column ranks.
* `Ideal.DemazureFiltration.uniqueOfForallNEqPowSmulTop`: a module whose `I`-adic filtration is a
  Demazure filtration of type `μ` carries no other.
* `Ideal.DemazureFiltration.adic`: over a discrete valuation ring, the `𝔪`-adic filtration of a
  module of exact type `μ`.

## Main results

* `Ideal.DemazureFiltration.pow_smul_top_le`: `I ^ i • ⊤ ≤ N i`.
* `Ideal.DemazureFiltration.N_sup_eq_bot`: the filtration vanishes at the largest part of `μ`.
* `Ideal.DemazureFiltration.hasFiniteProjectiveGradedPieces`: the graded pieces are finite
  projective over `A ⧸ I`, as an instance of `Ideal.Filtration.HasFiniteProjectiveGradedPieces`.
* `Ideal.DemazureFiltration.isTorsion'_powers`: every vector of `M` is killed by a power of each
  element of `I`.
* `Ideal.DemazureFiltration.finite_projective_rankAtStalk_gradedPiece`: the graded pieces are finite
  projective of rank `#{j | i < μ j}` over every `A`-algebra in which `I` becomes zero.
* `Ideal.DemazureFiltration.toGrassmannian_eq_iff`: the first step is `x` exactly when
  `N 1 = x.comapMkQ`.
* `Ideal.DemazureFiltration.subsingleton_of_forall_eq_zero`: a filtration of type zero forces
  `M = 0`.
* `Ideal.DemazureFiltration.nonempty_iff_of_forall_le_one`: a one-column filtration exists exactly
  when `I • M = 0` and `M` is finite locally free over `A ⧸ I` of the column rank.
* `Ideal.DemazureFiltration.nonempty_iff_of_forall_eq_zero`: a filtration of type zero exists
  exactly on the zero module.
* `Ideal.DemazureFiltration.N_succ_eq_of_le`: two Demazure filtrations of type `μ` that agree at
  step `i`, with `G.N (i + 1) ≤ F.N (i + 1)`, agree at step `i + 1`.
* `Ideal.DemazureFiltration.eq_of_forall_N_le`: comparable Demazure filtrations of the same type
  are equal.
* `Ideal.DemazureFiltration.eq_of_forall_N_eq_pow_smul_top`: if the `I`-adic filtration is a
  Demazure filtration `G` of type `μ`, every Demazure filtration of type `μ` is `G`.
* `Ideal.DemazureFiltration.length_quotient_N`: for maximal `I`, `M ⧸ N i` has length
  `∑ j, min i (μ j)`.
* `Ideal.DemazureFiltration.N_eq_pow_smul_top_of_length_eq`: for maximal `I`, `N i = I ^ i • ⊤`
  whenever `M ⧸ I ^ i • ⊤` has length `∑ j, min i (μ j)`.
* `Ideal.DemazureFiltration.N_eq_maximalIdeal_pow_smul_top`: over a discrete valuation ring, every
  Demazure filtration of a module of exact type `μ` is the `𝔪`-adic filtration.
* `Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff`: over a discrete
  valuation ring, the `𝔪`-adic filtration of `M` is a Demazure filtration of type `μ` exactly when
  `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j`.
* `Ideal.DemazureFiltration.sum_min_le_length_quotient_pow_smul_top`: for maximal `I`,
  `∑ j, min k (μ j)` is at most the length of `M ⧸ I ^ k • ⊤`.
* `Ideal.DemazureFiltration.nonempty_iff_sum_min_le`: over a discrete valuation ring,
  `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` carries a Demazure filtration of type `μ` exactly when the totals agree
  and `∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for every `k`.
* `Ideal.DemazureFiltration.nonempty_iff_dominates`: the same condition, as dominance of the
  partitions with parts `μ` and `ν`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter I, §1, for
  the dominance order, and Chapter II, §1, for the types of modules over a discrete valuation
  ring.
-/

public section

open Finset Module TensorProduct

namespace Ideal

variable {A : Type*} [CommRing A] (I : Ideal A) {ι : Type*} [Fintype ι] (μ : ι → ℕ)
  (M : Type*) [AddCommGroup M] [Module A M]

/-- A **Demazure filtration of type `μ`** on an `A`-module `M`: an `I`-filtration
`M = N 0 ⊇ N 1 ⊇ ⋯` that reaches `0` at every index bounding all parts of `μ`, whose graded
pieces `N i ⧸ N (i + 1)` are finite locally free over `A ⧸ I` of rank `#{j | i < μ j}`. Local
freeness is stated for the base change `(A ⧸ I) ⊗[A] (N i ⧸ N (i + 1))`; as `I` kills the graded
piece, this base change is the graded piece itself. -/
structure DemazureFiltration extends I.Filtration M where
  /-- The filtration starts at the whole module. -/
  N_zero : N 0 = ⊤
  /-- The filtration ends at zero once the index bounds every part of the type. -/
  N_eq_bot_of_forall_le : ∀ i, (∀ j, μ j ≤ i) → N i = ⊥
  /-- The graded pieces are finite projective over `A ⧸ I`. -/
  hasFiniteProjectiveGradedPieces : toFiltration.HasFiniteProjectiveGradedPieces
  /-- The `i`-th graded piece has rank `#{j | i < μ j}` at every prime of `A ⧸ I`. -/
  rankAtStalk_gr : ∀ i 𝔭, rankAtStalk (R := A ⧸ I)
    ((A ⧸ I) ⊗[A] (↥(N i) ⧸ (N (i + 1)).comap (N i).subtype)) 𝔭 = #{j | i < μ j}

namespace DemazureFiltration

variable {I μ M}

attribute [simp] N_zero

attribute [instance] hasFiniteProjectiveGradedPieces

/-- A Demazure filtration is determined by its underlying `I`-filtration. -/
theorem toFiltration_injective :
    Function.Injective (toFiltration : I.DemazureFiltration μ M → I.Filtration M) := by
  rintro ⟨F, -⟩ ⟨G, -⟩ rfl
  rfl

/-- Two Demazure filtrations agree when all their submodules agree. -/
@[ext]
theorem ext {F G : I.DemazureFiltration μ M} (h : ∀ i, F.N i = G.N i) : F = G :=
  toFiltration_injective (Ideal.Filtration.ext (funext h))

variable (F : I.DemazureFiltration μ M)

/-- The `I`-adic filtration lies below every Demazure filtration. -/
theorem pow_smul_top_le (i : ℕ) : I ^ i • (⊤ : Submodule A M) ≤ F.N i := by
  simpa [F.N_zero] using F.pow_smul_le i 0

/-- A Demazure filtration of type `μ` vanishes at the largest part of `μ`. -/
theorem N_sup_eq_bot : F.N (univ.sup μ) = ⊥ :=
  F.N_eq_bot_of_forall_le _ fun j ↦ le_sup (mem_univ j)

/-- The steps of a Demazure filtration are finite modules, since their graded pieces are finite. -/
theorem finite_N (F : I.DemazureFiltration μ M) (i : ℕ) : Module.Finite A (F.N i) := by
  obtain ⟨m, hm⟩ : ∃ m, F.N (i + m) = ⊥ :=
    ⟨univ.sup μ, F.N_eq_bot_of_forall_le _ fun j ↦
      (le_sup (mem_univ j)).trans (Nat.le_add_left _ _)⟩
  induction m generalizing i with
  | zero => exact (congrArg (fun N : Submodule A M ↦ Module.Finite A N) hm).mpr inferInstance
  | succ m ih =>
    have : Module.Finite A (F.N (i + 1)) := ih (i + 1) (by rwa [Nat.add_right_comm])
    have : Module.Finite A ((F.N (i + 1)).comap (F.N i).subtype) :=
      .equiv (Submodule.comapSubtypeEquivOfLe (F.mono i)).symm
    -- The graded piece is its own reduction modulo `I`.
    have : Module.Finite A (F.GradedPiece i) :=
      have : Module.Finite A ((A ⧸ I) ⊗[A] F.GradedPiece i) := .trans (A ⧸ I) _
      .equiv (quotTensorEquivQuotSMul _ I ≪≫ₗ
        Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot i))
    exact .of_submodule_quotient ((F.N (i + 1)).comap (F.N i).subtype)

include F in
/-- If `M` carries a Demazure filtration for `I`, every vector of `M` is killed by a power of each
element of `I`. -/
theorem isTorsion'_powers {x : A} (hx : x ∈ I) : Module.IsTorsion' M (Submonoid.powers x) := by
  refine (Submodule.isTorsion'_powers_iff x).mpr fun m ↦
    ⟨Finset.univ.sup μ, (Submodule.mem_bot A).mp ?_⟩
  rw [← F.N_eq_bot_of_forall_le _ fun j ↦ Finset.le_sup (Finset.mem_univ j)]
  exact F.pow_smul_top_le _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hx _) trivial)

/-- **The graded pieces over an algebra killed by `I`.** For every commutative `A`-algebra `S` in
which `I` becomes zero, the base change to `S` of the `i`-th graded piece of a Demazure filtration
of type `μ` is a finite projective `S`-module of rank `#{j | i < μ j}`. For instance, `A = W(R)`
and `I = (p)` for a perfect ring `R` of characteristic `p`, and `S = R` through the zeroth Witt
coefficient, so that `S = A ⧸ I`. -/
theorem finite_projective_rankAtStalk_gradedPiece (S : Type*) [CommRing S] [Algebra A S]
    (hS : I ≤ RingHom.ker (algebraMap A S)) (i : ℕ) :
    Module.Finite S (S ⊗[A] F.GradedPiece i) ∧ Module.Projective S (S ⊗[A] F.GradedPiece i) ∧
      ∀ q, rankAtStalk (R := S) (S ⊗[A] F.GradedPiece i) q = #{j | i < μ j} := by
  -- `S` is an algebra over `A ⧸ I`, over which the graded pieces are finite projective.
  let : Algebra (A ⧸ I) S := (Ideal.Quotient.lift I (algebraMap A S) hS).toAlgebra
  have : IsScalarTower A (A ⧸ I) S := .of_algebraMap_eq fun x ↦ (Ideal.Quotient.lift_mk I _ hS).symm
  let e := AlgebraTensorModule.cancelBaseChange A (A ⧸ I) S S (F.GradedPiece i)
  refine ⟨.equiv e, .of_equiv' e, fun q ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, F.rankAtStalk_gr]

/-- A Demazure filtration of type zero exists only on the zero module. -/
theorem subsingleton_of_forall_eq_zero (F : I.DemazureFiltration μ M) (hμ : ∀ j, μ j = 0) :
    Subsingleton M := by
  have h := F.N_eq_bot_of_forall_le 0 fun j ↦ (hμ j).le
  rw [F.N_zero] at h
  exact (Submodule.subsingleton_iff A).1 (subsingleton_iff_bot_eq_top.1 h.symm)

/-- A graded piece `P ⧸ Q` with `P = ⊥` is zero, so its base change is finite projective of
rank zero. -/
private theorem gr_of_eq_bot {P Q : Submodule A M} (hP : P = ⊥) :
    Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] (↥P ⧸ Q.comap P.subtype)) ∧
      Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] (↥P ⧸ Q.comap P.subtype)) ∧
      ∀ 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] (↥P ⧸ Q.comap P.subtype)) 𝔭 = 0 := by
  subst hP
  exact ⟨inferInstance, inferInstance, fun _ ↦ by simp⟩

/-- **One-column filtrations.** If every part of `μ` is at most one, a Demazure filtration of
type `μ` on `M` exists exactly when `I` kills `M` and `M` is finite locally free over `A ⧸ I` of
rank `#{j | 0 < μ j}`. The filtration is then `M ⊇ 0 ⊇ 0 ⊇ ⋯`. -/
theorem nonempty_iff_of_forall_le_one (hμ : ∀ j, μ j ≤ 1) :
    Nonempty (I.DemazureFiltration μ M) ↔ I • (⊤ : Submodule A M) = ⊥ ∧
      Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] M) ∧ Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] M) ∧
      ∀ 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] M) 𝔭 = #{j | 0 < μ j} := by
  constructor
  · rintro ⟨F⟩
    have h₁ : F.N 1 = ⊥ := F.N_eq_bot_of_forall_le 1 hμ
    let e := (Submodule.Subquotient.equivOfEqBotOfEqTop h₁ F.N_zero).baseChange A (A ⧸ I)
    refine ⟨eq_bot_iff.2 ?_, Module.Finite.equiv e, Module.Projective.of_equiv' e, fun 𝔭 ↦ ?_⟩
    · simpa [h₁] using F.pow_smul_top_le 1
    · rw [← rankAtStalk_eq_of_equiv e, F.rankAtStalk_gr]
  · rintro ⟨hI, _, _, hrank⟩
    -- The filtration `M ⊇ 0 ⊇ 0 ⊇ ⋯`; its zeroth graded piece is `M`, the later ones vanish.
    let e := (Submodule.Subquotient.equivOfEqBotOfEqTop
      (ite_eq_right one_ne_zero : (if 1 = 0 then ⊤ else ⊥ : Submodule A M) = ⊥)
      (ite_eq_left rfl : (if 0 = 0 then ⊤ else ⊥ : Submodule A M) = ⊤)).baseChange A (A ⧸ I)
    refine ⟨{
      N := fun i ↦ if i = 0 then ⊤ else ⊥
      mono := fun i ↦ by simp
      smul_le := fun i ↦ by split_ifs <;> simp [hI]
      N_zero := ite_eq_left rfl
      N_eq_bot_of_forall_le := fun i hi ↦ ?_
      hasFiniteProjectiveGradedPieces := ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      rankAtStalk_gr := fun i 𝔭 ↦ ?_ }⟩
    · rcases eq_or_ne i 0 with rfl | hi0
      · -- Type zero: the rank condition forces `M = 0`.
        have h0 : rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] M) = 0 := funext fun 𝔭 ↦ by
          rw [hrank, Pi.zero_apply, card_eq_zero, filter_eq_empty_iff]
          exact fun j _ ↦ (hi j).not_gt
        have := rankAtStalk_eq_zero_iff_subsingleton.1 h0
        have : Subsingleton M := ((Submodule.quotEquivOfEqBot _ hI).symm ≪≫ₗ
          (TensorProduct.quotTensorEquivQuotSMul M I).symm).toEquiv.subsingleton
        exact Subsingleton.elim _ _
      · exact ite_eq_right hi0
    · rcases i with _ | i
      · exact Module.Finite.equiv e.symm
      · exact (gr_of_eq_bot (ite_eq_right (t := ⊤) i.succ_ne_zero)).1
    · rcases i with _ | i
      · exact Module.Projective.of_equiv' e.symm
      · exact (gr_of_eq_bot (ite_eq_right (t := ⊤) i.succ_ne_zero)).2.1
    · rcases i with _ | i
      · exact (congrFun (rankAtStalk_eq_of_equiv e) 𝔭).trans (hrank 𝔭)
      · rw [(gr_of_eq_bot (ite_eq_right i.succ_ne_zero)).2.2, eq_comm, card_eq_zero,
          filter_eq_empty_iff]
        exact fun j _ ↦ ((hμ j).trans (Nat.le_add_left 1 i)).not_gt

section Grassmannian

/-- **Filtrations of type zero.** A Demazure filtration of type zero exists exactly on the zero
module. -/
theorem nonempty_iff_of_forall_eq_zero (hμ : ∀ j, μ j = 0) :
    Nonempty (I.DemazureFiltration μ M) ↔ Subsingleton M :=
  ⟨fun ⟨F⟩ ↦ F.subsingleton_of_forall_eq_zero hμ, fun _ ↦
    (nonempty_iff_of_forall_le_one fun j ↦ (hμ j).trans_le zero_le_one).2
      ⟨Subsingleton.elim _ _, inferInstance, inferInstance, fun 𝔭 ↦ by
        simp [hμ]⟩⟩

/-- Finiteness, projectivity and constant rank over `A ⧸ I` of a base change `(A ⧸ I) ⊗[A] X`,
transported along an isomorphism. -/
private theorem gr_of_linearEquiv {X Y : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module (A ⧸ I) Y] [Module.Finite (A ⧸ I) Y] [Module.Projective (A ⧸ I) Y] {r : ℕ}
    (hY : ∀ 𝔭, rankAtStalk (R := A ⧸ I) Y 𝔭 = r) (e : (A ⧸ I) ⊗[A] X ≃ₗ[A ⧸ I] Y) :
    Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] X) ∧ Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] X) ∧
      ∀ 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] X) 𝔭 = r :=
  ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm,
    fun 𝔭 ↦ (congrFun (rankAtStalk_eq_of_equiv e) 𝔭).trans (hY 𝔭)⟩

/-- The columns of `μ - 1` are those of `μ`, shifted by one. -/
private theorem card_filter_lt_sub_one (i : ℕ) : #{j | i < (μ - 1) j} = #{j | i + 1 < μ j} := by
  simp only [Pi.sub_apply, Pi.one_apply, lt_tsub_iff_right]

omit [Fintype ι] in
/-- Every part of `μ - 1` is at most `i` exactly when every part of `μ` is at most `i + 1`. -/
private theorem forall_sub_one_le_iff (i : ℕ) : (∀ j, (μ - 1) j ≤ i) ↔ ∀ j, μ j ≤ i + 1 := by
  simp only [Pi.sub_apply, Pi.one_apply, tsub_le_iff_right]

section toGrassmannian

variable (F : I.DemazureFiltration μ M)

/-- The first step `N 1` of a Demazure filtration contains `I • M`. -/
theorem smul_top_le_N_one : I • ⊤ ≤ F.N 1 := by
  simpa using F.pow_smul_top_le 1

/-- **The first step of a Demazure filtration**, as a point of the Grassmannian: the quotient
`M ⧸ N 1` of `M ⧸ I • M`, which is finite locally free of rank `#{j | 0 < μ j}` over `A ⧸ I`. -/
noncomputable def toGrassmannian :
    Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j} :=
  have e := (Submodule.subquotientEquivOfEqTop (F.N 1) F.N_zero).baseChange A (A ⧸ I) ≪≫ₗ
    quotTensorQuotEquivQuotQuot F.smul_top_le_N_one
      ((Submodule.orderIsoOfAlgebraMapSurjective Ideal.Quotient.mk_surjective).symm
        ((F.N 1).map (I • ⊤ : Submodule A M).mkQ)) (by
      rw [← Submodule.orderIsoOfAlgebraMapSurjective_apply Ideal.Quotient.mk_surjective]
      exact OrderIso.apply_symm_apply _ _)
  { toSubmodule := (Submodule.orderIsoOfAlgebraMapSurjective Ideal.Quotient.mk_surjective).symm
      ((F.N 1).map (I • ⊤ : Submodule A M).mkQ)
    finite_quotient := Module.Finite.equiv e
    projective_quotient := Module.Projective.of_equiv' e
    rankAtStalk_eq 𝔭 := by rw [← rankAtStalk_eq_of_equiv e, F.rankAtStalk_gr] }

/-- The underlying `A`-submodule of the first step `F.toGrassmannian` is the image of `N 1` in
`M ⧸ I • M`. -/
theorem restrictScalars_toGrassmannian :
    F.toGrassmannian.toSubmodule.restrictScalars A = (F.N 1).map (I • ⊤ : Submodule A M).mkQ := by
  rw [← Submodule.orderIsoOfAlgebraMapSurjective_apply Ideal.Quotient.mk_surjective]
  exact OrderIso.apply_symm_apply _ _

@[simp]
theorem comapMkQ_toGrassmannian : F.toGrassmannian.comapMkQ = F.N 1 := by
  rw [Grassmannian.comapMkQ_def, restrictScalars_toGrassmannian, Submodule.comap_map_mkQ,
    sup_eq_right.2 F.smul_top_le_N_one]

/-- The first step of `F` is the Grassmannian point `x` exactly when `N 1 = x.comapMkQ`. -/
theorem toGrassmannian_eq_iff
    {x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j}} :
    F.toGrassmannian = x ↔ F.N 1 = x.comapMkQ := by
  rw [← Grassmannian.comapMkQ_inj, comapMkQ_toGrassmannian]

/-- The steps `N (i + 1)` lie in `P = N 1`, so restricting them to `P` and mapping back to `M` gives
them again. -/
theorem map_subtype_comap_N_succ {P : Submodule A M} (hP : F.N 1 = P) (i : ℕ) :
    ((F.N (i + 1)).comap P.subtype).map P.subtype = F.N (i + 1) := by
  rw [Submodule.map_comap_subtype, inf_eq_right, ← hP]
  exact F.antitone (Nat.le_add_left 1 i)

/-- The graded pieces of the tail are those of the original filtration, one step further. -/
private theorem gr_tail {P : Submodule A M} (hP : F.N 1 = P) (i : ℕ) :
    Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] (↥((F.N (i + 1)).comap P.subtype) ⧸
      ((F.N (i + 1 + 1)).comap P.subtype).comap ((F.N (i + 1)).comap P.subtype).subtype)) ∧
    Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] (↥((F.N (i + 1)).comap P.subtype) ⧸
      ((F.N (i + 1 + 1)).comap P.subtype).comap ((F.N (i + 1)).comap P.subtype).subtype)) ∧
    ∀ 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] (↥((F.N (i + 1)).comap P.subtype) ⧸
      ((F.N (i + 1 + 1)).comap P.subtype).comap ((F.N (i + 1)).comap P.subtype).subtype)) 𝔭 =
      #{j | i < (μ - 1) j} := by
  refine gr_of_linearEquiv (fun 𝔭 ↦ (F.rankAtStalk_gr (i + 1) 𝔭).trans
      (card_filter_lt_sub_one i).symm)
    (((P.subtype.mapSubquotientEquivOfInjective P.injective_subtype _ _).symm ≪≫ₗ
      Submodule.subquotientEquivOfEq _ _ _ _ (F.map_subtype_comap_N_succ hP (i + 1))
        (F.map_subtype_comap_N_succ hP i)).baseChange A (A ⧸ I))

/-- **The rest of a Demazure filtration.** The steps `N (i + 1)` of a Demazure filtration of type
`μ` on `M`, restricted to `P = N 1`, form a Demazure filtration of the shifted type `μ - 1` on `P`.
The submodule `P` is a parameter, so that the tail can be stated on any submodule known to be
equal to `N 1`. -/
noncomputable def tail {P : Submodule A M} (hP : F.N 1 = P) : I.DemazureFiltration (μ - 1) P where
  N i := (F.N (i + 1)).comap P.subtype
  mono i := Submodule.comap_mono (F.mono (i + 1))
  smul_le i := (Submodule.smul_comap_le_comap_smul _ _ _).trans
    (Submodule.comap_mono (F.smul_le (i + 1)))
  N_zero := by rw [hP, Submodule.comap_subtype_self]
  N_eq_bot_of_forall_le i hi := by
    rw [F.N_eq_bot_of_forall_le (i + 1) ((forall_sub_one_le_iff i).1 hi), Submodule.comap_bot,
      Submodule.ker_subtype]
  hasFiniteProjectiveGradedPieces :=
    ⟨fun i ↦ (gr_tail F hP i).1, fun i ↦ (gr_tail F hP i).2.1⟩
  rankAtStalk_gr i := (gr_tail F hP i).2.2

@[simp]
theorem tail_N {P : Submodule A M} (hP : F.N 1 = P) (i : ℕ) :
    (F.tail hP).N i = (F.N (i + 1)).comap P.subtype :=
  (rfl)

end toGrassmannian

section cons

variable (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j})
  (G : I.DemazureFiltration (μ - 1) x.comapMkQ)

/-- The steps of `cons x G`: `M`, then the images in `M` of the steps of `G`. -/
private def consN : ℕ → Submodule A M
  | 0 => ⊤
  | i + 1 => (G.N i).map x.comapMkQ.subtype

/-- The graded pieces of `cons x G`: the zeroth is `M ⧸ x.comapMkQ`, whose base change to `A ⧸ I`
is the quotient of `M ⧸ I • M` by `x`, and the later ones are those of `G`. -/
private theorem gr_cons (i : ℕ) :
    Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(consN x G i) ⧸
      (consN x G (i + 1)).comap (consN x G i).subtype)) ∧
    Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(consN x G i) ⧸
      (consN x G (i + 1)).comap (consN x G i).subtype)) ∧
    ∀ 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] (↥(consN x G i) ⧸
      (consN x G (i + 1)).comap (consN x G i).subtype)) 𝔭 = #{j | i < μ j} := by
  rcases i with _ | i
  · have h : consN x G 1 = x.comapMkQ := by
      rw [consN, G.N_zero, Submodule.map_subtype_top]
    exact gr_of_linearEquiv x.rankAtStalk_eq
      ((Submodule.subquotientEquivOfEqTop (consN x G 1) rfl ≪≫ₗ
        Submodule.quotEquivOfEq _ _ h).baseChange A (A ⧸ I) ≪≫ₗ
      quotTensorQuotEquivQuotQuot x.smul_top_le_comapMkQ x.toSubmodule x.map_mkQ_comapMkQ.symm)
  · exact gr_of_linearEquiv (fun 𝔭 ↦ (G.rankAtStalk_gr i 𝔭).trans (card_filter_lt_sub_one i))
      ((x.comapMkQ.subtype.mapSubquotientEquivOfInjective x.comapMkQ.injective_subtype
        (G.N (i + 1)) (G.N i)).baseChange A (A ⧸ I))

/-- **Extending a Demazure filtration by a first step.** For a quotient `x` of `M ⧸ I • M` which is
finite locally free of rank `#{j | 0 < μ j}` over `A ⧸ I`, and a Demazure filtration `G` of type
`μ - 1` on the kernel `x.comapMkQ` of `M → (M ⧸ I • M) ⧸ x`, the filtration
`M ⊇ G 0 ⊇ G 1 ⊇ ⋯` is a Demazure filtration of type `μ` on `M`. -/
noncomputable def cons : I.DemazureFiltration μ M where
  N := consN x G
  mono
    | 0 => le_top
    | i + 1 => Submodule.map_mono (G.mono i)
  smul_le
    | 0 => by
      rw [consN, consN, G.N_zero, Submodule.map_subtype_top]
      exact x.smul_top_le_comapMkQ
    | i + 1 => by
      rw [consN, consN, ← Submodule.map_smul'']
      exact Submodule.map_mono (G.smul_le i)
  N_zero := rfl
  N_eq_bot_of_forall_le
    | 0, hi => by
      -- Type zero: `x` has rank zero, so `x.comapMkQ = M`, while `G` forces `x.comapMkQ = 0`.
      have h₀ (j : ι) : μ j = 0 := Nat.le_zero.1 (hi j)
      have : Subsingleton x.comapMkQ := G.subsingleton_of_forall_eq_zero fun j ↦ by simp [h₀ j]
      have hrank : rankAtStalk (R := A ⧸ I) ((M ⧸ I • (⊤ : Submodule A M)) ⧸ x.toSubmodule) = 0 :=
        funext fun 𝔭 ↦ by simp [x.rankAtStalk_eq 𝔭, h₀]
      have hx : x.toSubmodule = ⊤ := Submodule.Quotient.subsingleton_iff.1
        (rankAtStalk_eq_zero_iff_subsingleton.1 hrank)
      have htop : x.comapMkQ = ⊤ := by
        rw [Grassmannian.comapMkQ_def, hx, Submodule.restrictScalars_top, Submodule.comap_top]
      exact htop.symm.trans Submodule.eq_bot_of_subsingleton
    | i + 1, hi => by
      rw [consN, G.N_eq_bot_of_forall_le i ((forall_sub_one_le_iff i).2 hi), Submodule.map_bot]
  hasFiniteProjectiveGradedPieces :=
    ⟨fun i ↦ (gr_cons x G i).1, fun i ↦ (gr_cons x G i).2.1⟩
  rankAtStalk_gr i := (gr_cons x G i).2.2

@[simp]
theorem cons_N_succ (i : ℕ) : (cons x G).N (i + 1) = (G.N i).map x.comapMkQ.subtype :=
  (rfl)

theorem cons_N_one : (cons x G).N 1 = x.comapMkQ := by
  rw [cons_N_succ, G.N_zero, Submodule.map_subtype_top]

@[simp]
theorem toGrassmannian_cons : (cons x G).toGrassmannian = x :=
  (toGrassmannian_eq_iff _).2 (cons_N_one x G)

end cons

/-- **The fibres of the first step.** The Demazure filtrations of type `μ` on `M` whose first step
is `x` are the Demazure filtrations of type `μ - 1` on the kernel `x.comapMkQ` of
`M → (M ⧸ I • M) ⧸ x`. -/
noncomputable def fiberEquiv
    (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j}) :
    {F : I.DemazureFiltration μ M // F.toGrassmannian = x} ≃
      I.DemazureFiltration (μ - 1) x.comapMkQ where
  toFun F := F.val.tail ((toGrassmannian_eq_iff _).1 F.property)
  invFun G := ⟨cons x G, toGrassmannian_cons x G⟩
  left_inv F := Subtype.ext <| ext fun
    | 0 => by rw [N_zero, N_zero]
    | i + 1 => by
      rw [cons_N_succ, tail_N,
        F.val.map_subtype_comap_N_succ ((toGrassmannian_eq_iff _).1 F.property)]
  right_inv G := ext fun i ↦ by
    rw [tail_N, cons_N_succ, Submodule.comap_map_eq_of_injective x.comapMkQ.injective_subtype]

@[simp]
theorem fiberEquiv_apply
    (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j})
    (F : {F : I.DemazureFiltration μ M // F.toGrassmannian = x}) :
    fiberEquiv x F = F.val.tail ((toGrassmannian_eq_iff _).1 F.property) :=
  (rfl)

@[simp]
theorem coe_fiberEquiv_symm_apply
    (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j})
    (G : I.DemazureFiltration (μ - 1) x.comapMkQ) :
    ((fiberEquiv x).symm G : I.DemazureFiltration μ M) = cons x G :=
  (rfl)

/-- **Demazure filtrations by their first step.** A Demazure filtration of type `μ` on `M` is the
same as a point `x` of the Grassmannian of quotients of `M ⧸ I • M` which are finite locally free
of rank `#{j | 0 < μ j}` over `A ⧸ I`, together with a Demazure filtration of type `μ - 1` on the
kernel `x.comapMkQ` of `M → (M ⧸ I • M) ⧸ x`. -/
noncomputable def equivSigma : I.DemazureFiltration μ M ≃
    Σ x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j},
      I.DemazureFiltration (μ - 1) x.comapMkQ :=
  (Equiv.sigmaFiberEquiv toGrassmannian).symm.trans (Equiv.sigmaCongrRight fiberEquiv)

@[simp]
theorem equivSigma_apply (F : I.DemazureFiltration μ M) :
    equivSigma F = ⟨F.toGrassmannian, F.tail F.comapMkQ_toGrassmannian.symm⟩ :=
  (rfl)

@[simp]
theorem equivSigma_symm_apply
    (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) #{j | 0 < μ j})
    (G : I.DemazureFiltration (μ - 1) x.comapMkQ) :
    equivSigma.symm ⟨x, G⟩ = cons x G :=
  (rfl)

end Grassmannian

section Congr

variable {J K : Ideal A} {M' M'' : Type*} [AddCommGroup M'] [Module A M'] [AddCommGroup M'']
  [Module A M'']

/-- The image of a Demazure filtration under a linear equivalence, for an ideal equal to `I`. -/
private noncomputable def congrAux (h : I = J) (e : M ≃ₗ[A] M') (F : I.DemazureFiltration μ M) :
    J.DemazureFiltration μ M' :=
  -- The graded pieces of the image are those of `F`.
  have hgr i := by
    exact gr_of_linearEquiv (F.rankAtStalk_gr i)
      ((e.toLinearMap.mapSubquotientEquivOfInjective e.injective (F.N (i + 1)) (F.N i)).baseChange
        A (A ⧸ I))
  { N i := (F.N i).map e.toLinearMap
    mono i := Submodule.map_mono (F.mono i)
    smul_le i := by
      rw [← h, ← Submodule.map_smul'']
      exact Submodule.map_mono (F.smul_le i)
    N_zero := by rw [F.N_zero, Submodule.map_top, LinearEquiv.range]
    N_eq_bot_of_forall_le i hi := by rw [F.N_eq_bot_of_forall_le i hi, Submodule.map_bot]
    hasFiniteProjectiveGradedPieces := by
      subst h
      exact ⟨fun i ↦ (hgr i).1, fun i ↦ (hgr i).2.1⟩
    rankAtStalk_gr i := by subst h; exact (hgr i).2.2 }

/-- **Transport of Demazure filtrations.** An equality `I = J` of ideals and a linear equivalence
`e : M ≃ₗ[A] M'` identify the Demazure filtrations of type `μ` on `M` for `I` with those on `M'`
for `J`, by taking images of the steps under `e`. -/
noncomputable def congr (h : I = J) (e : M ≃ₗ[A] M') :
    I.DemazureFiltration μ M ≃ J.DemazureFiltration μ M' where
  toFun := congrAux h e
  invFun := congrAux h.symm e.symm
  left_inv F := ext fun i ↦ by simp [congrAux, ← Submodule.map_comp]
  right_inv F := ext fun i ↦ by simp [congrAux, ← Submodule.map_comp]

/-- The steps of the transported filtration are the images of the steps. -/
@[simp]
theorem congr_N (h : I = J) (e : M ≃ₗ[A] M') (F : I.DemazureFiltration μ M) (i : ℕ) :
    (congr h e F).N i = (F.N i).map e.toLinearMap :=
  (rfl)

/-- An element lies in a step of a filtration exactly when its image lies in the corresponding step
of the transported filtration. -/
theorem apply_mem_congr_N_iff {h : I = J} {e : M ≃ₗ[A] M'} {F : I.DemazureFiltration μ M} {i : ℕ}
    {x : M} : e x ∈ (congr h e F).N i ↔ x ∈ F.N i := by
  rw [congr_N]
  exact e.injective.mem_set_image

/-- The inverse of transport is transport along the inverse. -/
@[simp]
theorem congr_symm (h : I = J) (e : M ≃ₗ[A] M') :
    (congr h e : I.DemazureFiltration μ M ≃ _).symm = congr h.symm e.symm :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : (congr rfl (.refl A M) : I.DemazureFiltration μ M ≃ _) = .refl _ :=
  Equiv.ext fun F ↦ ext fun i ↦ by simp

/-- Transport along an automorphism that fixes every element does nothing. -/
theorem congr_eq_self {e : M ≃ₗ[A] M} (he : ∀ x, e x = x) (F : I.DemazureFiltration μ M) :
    congr rfl e F = F := by
  rw [show e = .refl A M from LinearEquiv.ext he, congr_refl, Equiv.refl_apply]

/-- Transport along a composite is the composite of the transports. -/
theorem congr_trans (h : I = J) (h' : J = K) (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'') :
    (congr h e : I.DemazureFiltration μ M ≃ _).trans (congr h' e') =
      congr (h.trans h') (e.trans e') :=
  Equiv.ext fun F ↦ ext fun i ↦ by
    simp [← LinearEquiv.comp_coe, Submodule.map_comp]

end Congr

section ExactType

/-- **Rigidity of a step.** If two Demazure filtrations of type `μ` agree at step `i` and
`G.N (i + 1) ≤ F.N (i + 1)`, they agree at step `i + 1`. -/
theorem N_succ_eq_of_le (F G : I.DemazureFiltration μ M) {i : ℕ} (hi : F.N i = G.N i)
    (hle : G.N (i + 1) ≤ F.N (i + 1)) : F.N (i + 1) = G.N (i + 1) := by
  -- The quotient map between the `i`-th graded pieces is a surjection of finite locally free
  -- `A ⧸ I`-modules of the same rank `#{j | i < μ j}`, hence injective. First, the `i`-th graded
  -- piece of `F`, read on `G.N i`.
  obtain ⟨_, _, hF⟩ := gr_of_linearEquiv (F.rankAtStalk_gr i)
    ((Submodule.subquotientEquivOfEq _ _ _ _ rfl hi.symm).baseChange A (A ⧸ I))
  have hle' : (G.N (i + 1)).comap (G.N i).subtype ≤ (F.N (i + 1)).comap (G.N i).subtype :=
    Submodule.comap_mono hle
  have hinj := (Module.bijective_of_surjective_of_rankAtStalk_quotient_tensorProduct_eq
    (G.smul_top_gr_eq_bot i) (Submodule.factor_surjective hle')
    fun m _ ↦ (G.rankAtStalk_gr i _).trans (hF _).symm).1
  -- An element `x` of `F.N (i + 1) ≤ G.N i` is sent to `0` by that injective map, so it lies in
  -- `G.N (i + 1)`.
  have hF' : F.N (i + 1) ≤ G.N i := hi ▸ F.mono i
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hx' : (⟨x, hF' hx⟩ : G.N i) ∈ (G.N (i + 1)).comap (G.N i).subtype :=
    (Submodule.Quotient.mk_eq_zero _).1 <| (injective_iff_map_eq_zero _).1 hinj _ <|
      (Submodule.Quotient.mk_eq_zero ((F.N (i + 1)).comap (G.N i).subtype)).2 hx
  exact hx'

/-- **Comparable Demazure filtrations of the same type are equal.** If `G.N i ≤ F.N i` for every
`i`, then `F = G`: a Demazure filtration of type `μ` cannot be strictly enlarged at any step
without changing the rank of a graded piece. -/
theorem eq_of_forall_N_le (F G : I.DemazureFiltration μ M) (h : ∀ i, G.N i ≤ F.N i) : F = G :=
  ext fun i ↦ by
    induction i with
    | zero => rw [N_zero, N_zero]
    | succ i ih => exact F.N_succ_eq_of_le G ih (h (i + 1))

/-- **Uniqueness over the exact type.** If the `I`-adic filtration `I ^ i • M` is the underlying
filtration of a Demazure filtration `G` of type `μ`, then every Demazure filtration of type `μ` on
`M` is `G`, since it contains the `I`-adic one at every step. -/
theorem eq_of_forall_N_eq_pow_smul_top (F G : I.DemazureFiltration μ M)
    (hG : ∀ i, G.N i = I ^ i • ⊤) : F = G :=
  F.eq_of_forall_N_le G fun i ↦ (hG i).trans_le (F.pow_smul_top_le i)

/-- A module whose `I`-adic filtration is a Demazure filtration `G` of type `μ` carries exactly one
Demazure filtration of type `μ`, namely `G`. This is the pointwise content of the Demazure
resolution being an isomorphism over the locus of exact type `μ`. -/
@[instance_reducible]
noncomputable def uniqueOfForallNEqPowSmulTop (G : I.DemazureFiltration μ M)
    (hG : ∀ i, G.N i = I ^ i • ⊤) : Unique (I.DemazureFiltration μ M) where
  default := G
  uniq F := F.eq_of_forall_N_eq_pow_smul_top G hG

/-- **The `I`-adic filtration over the exact type.** If `I ^ i • M` vanishes at every index `i`
bounding all parts of `μ`, and its graded pieces `I ^ i • M ⧸ I ^ (i + 1) • M` are finite projective
over `A ⧸ I` of rank `#{j | i < μ j}` at every prime, that is, if `M` has exact type `μ` over the
whole base, then the `I`-adic filtration is a Demazure filtration of type `μ`. By
`Ideal.DemazureFiltration.eq_of_forall_N_eq_pow_smul_top` it is then the only one. -/
noncomputable def ofStableFiltration
    (hbot : ∀ i, (∀ j, μ j ≤ i) → I ^ i • (⊤ : Submodule A M) = ⊥)
    (hfin : ∀ i, Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)))
    (hproj : ∀ i, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)))
    (hrank : ∀ i 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)) 𝔭 =
        #{j | i < μ j}) :
    I.DemazureFiltration μ M where
  toFiltration := I.stableFiltration ⊤
  N_zero := by simp
  N_eq_bot_of_forall_le := hbot
  hasFiniteProjectiveGradedPieces := ⟨hfin, hproj⟩
  rankAtStalk_gr := hrank

@[simp]
theorem ofStableFiltration_N
    (hbot : ∀ i, (∀ j, μ j ≤ i) → I ^ i • (⊤ : Submodule A M) = ⊥)
    (hfin : ∀ i, Module.Finite (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)))
    (hproj : ∀ i, Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)))
    (hrank : ∀ i 𝔭, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] (↥(I ^ i • ⊤ : Submodule A M) ⧸
      (I ^ (i + 1) • ⊤ : Submodule A M).comap (I ^ i • ⊤ : Submodule A M).subtype)) 𝔭 =
        #{j | i < μ j}) (i : ℕ) :
    (ofStableFiltration hbot hfin hproj hrank).N i = I ^ i • ⊤ :=
  (rfl)

end ExactType

end DemazureFiltration

section IsMaximal

variable {I μ M} [I.IsMaximal]

namespace DemazureFiltration

/-- **Demazure filtrations at a field point.** For a maximal ideal `I`, an `I`-filtration from `⊤`
to `⊥` whose `i`-th graded piece has length `#{j | i < μ j}` over `A` is a Demazure filtration of
type `μ`: over the field `A ⧸ I` the graded pieces are vector spaces, of these dimensions. -/
noncomputable def ofLength (F : I.Filtration M) (h₀ : F.N 0 = ⊤)
    (hbot : ∀ i, (∀ j, μ j ≤ i) → F.N i = ⊥)
    (hlen : ∀ i, Module.length A (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) =
      #{j | i < μ j}) :
    I.DemazureFiltration μ M where
  toFiltration := F
  N_zero := h₀
  N_eq_bot_of_forall_le := hbot
  hasFiniteProjectiveGradedPieces :=
    { finite_reducedSubquotient_succ i := TauCeti.finite_quotient_tensor_of_length_ne_top I
        ((hlen i).trans_ne (ENat.natCast_ne_top _))
      projective_reducedSubquotient_succ _ := by
        let := Ideal.Quotient.field I
        exact Module.Projective.of_free }
  rankAtStalk_gr i 𝔭 := by
    have := TauCeti.finite_quotient_tensor_of_length_ne_top I
      ((hlen i).trans_ne (ENat.natCast_ne_top _))
    exact_mod_cast (TauCeti.rankAtStalk_quotient_tensor_eq_length I (F.smul_top_gr_eq_bot i)
      𝔭).trans (hlen i)

@[simp]
theorem toFiltration_ofLength (F : I.Filtration M) (h₀ : F.N 0 = ⊤)
    (hbot : ∀ i, (∀ j, μ j ≤ i) → F.N i = ⊥)
    (hlen : ∀ i, Module.length A (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) =
      #{j | i < μ j}) :
    (ofLength F h₀ hbot hlen).toFiltration = F :=
  (rfl)

variable (F : I.DemazureFiltration μ M)

/-- For a maximal ideal `I`, the `i`-th graded piece of a Demazure filtration has length
`#{j | i < μ j}` over `A`. Together with `ofLength`, this says that at a field point the graded
rank conditions are exactly these length conditions. -/
theorem length_gr (i : ℕ) :
    Module.length A (↥(F.N i) ⧸ (F.N (i + 1)).comap (F.N i).subtype) = #{j | i < μ j} := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (Ideal.IsMaximal.ne_top ‹_›)
  rw [← TauCeti.rankAtStalk_quotient_tensor_eq_length I (F.toFiltration.smul_top_gr_eq_bot i)
    (Classical.arbitrary _), F.rankAtStalk_gr]

/-- For a maximal ideal `I`, the quotient `M ⧸ N i` by the `i`-th step of a Demazure filtration
has length `∑ j, min i (μ j)`. -/
theorem length_quotient_N (i : ℕ) :
    Module.length A (M ⧸ F.N i) = (∑ j, min i (μ j) : ℕ) := by
  induction i with
  | zero => simp [F.N_zero]
  | succ i ih =>
    rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (F.mono i), F.length_gr, ih,
      sum_min_add_one, Nat.cast_add, add_comm]

/-- For a maximal ideal `I`, the truncations of the `I`-adic filtration are at least as long as
those of a Demazure filtration of type `μ`: `∑ j, min k (μ j) ≤ length (M ⧸ I ^ k M)`. -/
theorem sum_min_le_length_quotient_pow_smul_top (F : I.DemazureFiltration μ M) (k : ℕ) :
    ((∑ j, min k (μ j) : ℕ) : ℕ∞) ≤ Module.length A (M ⧸ I ^ k • (⊤ : Submodule A M)) :=
  F.length_quotient_N k ▸ TauCeti.length_quotient_anti (F.pow_smul_top_le k)

/-- For a maximal ideal `I`, a module carrying a Demazure filtration of type `μ` has length
`∑ j, μ j`. -/
theorem length_eq_sum (F : I.DemazureFiltration μ M) : Module.length A M = (∑ j, μ j : ℕ) := by
  have h := F.length_quotient_N (univ.sup μ)
  rw [F.N_sup_eq_bot, (Submodule.quotEquivOfEqBot _ rfl).length_eq] at h
  rw [h, sum_congr rfl fun j _ ↦ min_eq_right (le_sup (mem_univ j))]

/-- For a maximal ideal `I`, the `i`-th step of a Demazure filtration of type `μ` is the `I`-adic
one, `I ^ i • ⊤`, whenever `M ⧸ I ^ i • ⊤` has the length `∑ j, min i (μ j)` of a module of exact
type `μ`. -/
theorem N_eq_pow_smul_top_of_length_eq {i : ℕ}
    (h : Module.length A (M ⧸ I ^ i • (⊤ : Submodule A M)) = (∑ j, min i (μ j) : ℕ)) :
    F.N i = I ^ i • ⊤ := by
  refine le_antisymm ?_ (F.pow_smul_top_le i)
  have hlen := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add (F.pow_smul_top_le i)
  rw [h, F.length_quotient_N] at hlen
  have h0 : Module.length A (↥(F.N i) ⧸ (I ^ i • ⊤ : Submodule A M).comap (F.N i).subtype) = 0 :=
    WithTop.add_right_cancel (ENat.natCast_ne_top _) (hlen.symm.trans (zero_add _).symm)
  rwa [Module.length_eq_zero_iff, Submodule.Subquotient.subsingleton_iff] at h0

end DemazureFiltration

end IsMaximal

section DiscreteValuationRing

open IsLocalRing

variable {μ M} [IsDomain A] [IsDiscreteValuationRing A]

namespace DemazureFiltration

/-- **Existence over the exact type.** Over a discrete valuation ring with maximal ideal `𝔪`, the
`𝔪`-adic filtration `𝔪 ^ i • ⊤` of a module `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j` is a Demazure filtration of
type `μ`. -/
noncomputable def adic (f : M ≃ₗ[A] ∀ j, A ⧸ maximalIdeal A ^ μ j) :
    (maximalIdeal A).DemazureFiltration μ M :=
  ofLength ((maximalIdeal A).stableFiltration ⊤) (by simp)
    (fun i hi ↦ by
      rw [stableFiltration_N, ← (Submodule.map_injective_of_injective f.injective).eq_iff,
        Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Submodule.map_bot]
      refine Submodule.le_annihilator_iff.1 ?_
      rw [Submodule.annihilator_top, Module.annihilator_pi]
      exact le_iInf fun j ↦ (Ideal.pow_le_pow_right (hi j)).trans Ideal.annihilator_quotient.ge)
    (fun i ↦ by
      have h :=
        TauCeti.IsDiscreteValuationRing.length_pow_maximalIdeal_smul_top_quotient_smul_top f i
      rw [← Submodule.comap_subtype_smul, ← Submodule.mul_smul, ← pow_succ'] at h
      rw [stableFiltration_N, stableFiltration_N]
      exact h)

@[simp]
theorem adic_N (f : M ≃ₗ[A] ∀ j, A ⧸ maximalIdeal A ^ μ j) (i : ℕ) :
    (adic f).N i = maximalIdeal A ^ i • ⊤ :=
  (rfl)

/-- **Uniqueness over the exact type.** Over a discrete valuation ring with maximal ideal `𝔪`,
every Demazure filtration of type `μ` on a module `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j` is the `𝔪`-adic
filtration. -/
theorem N_eq_maximalIdeal_pow_smul_top (F : (maximalIdeal A).DemazureFiltration μ M)
    (f : M ≃ₗ[A] ∀ j, A ⧸ maximalIdeal A ^ μ j) (i : ℕ) :
    F.N i = maximalIdeal A ^ i • ⊤ := by
  rw [F.eq_of_forall_N_eq_pow_smul_top (adic f) (adic_N f), adic_N]

/-- Over a discrete valuation ring, a module `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j` of exact type `μ` carries
exactly one Demazure filtration of type `μ`, the `𝔪`-adic one. -/
@[instance_reducible]
noncomputable def uniqueOfLinearEquiv (f : M ≃ₗ[A] ∀ j, A ⧸ maximalIdeal A ^ μ j) :
    Unique ((maximalIdeal A).DemazureFiltration μ M) :=
  uniqueOfForallNEqPowSmulTop (adic f) (adic_N f)

/-- **The exact type over a discrete valuation ring.** The `𝔪`-adic filtration of `M` is a Demazure
filtration of type `μ` exactly when `M ≃ ∏ j, A ⧸ 𝔪 ^ μ j`. -/
theorem exists_forall_N_eq_maximalIdeal_pow_smul_top_iff :
    (∃ F : (maximalIdeal A).DemazureFiltration μ M, ∀ i, F.N i = maximalIdeal A ^ i • ⊤) ↔
      Nonempty (M ≃ₗ[A] ∀ j, A ⧸ maximalIdeal A ^ μ j) := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨adic f, adic_N f⟩⟩
  have hM : IsFiniteLength A M :=
    Module.length_ne_top_iff.1 (F.length_eq_sum.trans_ne (ENat.natCast_ne_top _))
  exact (TauCeti.IsDiscreteValuationRing.nonempty_linearEquiv_pi_quotient_pow_iff_forall_length_eq
    hM).2 fun k ↦ hF k ▸ F.length_quotient_N k

variable {κ : Type*} [Fintype κ] {ν : κ → ℕ}

/-- **The type of a module is dominated by the type of its Demazure filtrations.** Over a discrete
valuation ring with maximal ideal `𝔪`, if `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` carries a Demazure filtration of
type `μ`, then `∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for every `k`. -/
theorem sum_min_le (F : (maximalIdeal A).DemazureFiltration μ M)
    (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l) (k : ℕ) :
    ∑ j, min k (μ j) ≤ ∑ l, min k (ν l) := by
  have h := F.sum_min_le_length_quotient_pow_smul_top k
  rw [TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top f] at h
  exact_mod_cast h

/-- Over a discrete valuation ring with maximal ideal `𝔪`, if `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` carries a
Demazure filtration of type `μ`, then `μ` and `ν` have the same total `∑ j, μ j = ∑ l, ν l`, the
length of `M`. -/
theorem sum_eq (F : (maximalIdeal A).DemazureFiltration μ M)
    (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l) : ∑ j, μ j = ∑ l, ν l := by
  have h := F.length_eq_sum
  rw [f.length_eq, TauCeti.IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal] at h
  exact_mod_cast h.symm

/-- For `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` and finite sets `S l ⊆ ℕ`, the `𝔪`-filtration of `M` whose
`i`-th step is `∏ l, 𝔪 ^ #{a ∈ S l | a < i} (A ⧸ 𝔪 ^ ν l)`, the exponent being
`Nat.count (· ∈ S l) i`: in the summand `l`, the step from `i` to `i + 1` multiplies by `𝔪`
exactly when `i ∈ S l`. -/
private noncomputable def piFiltration (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l)
    (S : κ → Finset ℕ) : (maximalIdeal A).Filtration M where
  N i := (Submodule.pi Set.univ fun l ↦
    (maximalIdeal A ^ Nat.count (· ∈ S l) i • ⊤ :
      Submodule A (A ⧸ maximalIdeal A ^ ν l))).comap f.toLinearMap
  mono i := Submodule.comap_mono (Submodule.pi_mono fun l _ ↦ Submodule.smul_mono_left
    (Ideal.pow_le_pow_right (Nat.count_monotone _ i.le_succ)))
  smul_le i := (Submodule.smul_comap_le_comap_smul _ _ _).trans <| Submodule.comap_mono <|
    Submodule.smul_le.2 fun r hr x hx l _ ↦ by
      have h := Submodule.smul_mem_smul hr (hx l (Set.mem_univ l))
      rw [← Submodule.mul_smul, ← pow_succ'] at h
      refine Submodule.smul_mono_left (Ideal.pow_le_pow_right ?_) h
      rw [Nat.count_succ]
      split_ifs <;> omega

/-- The quotient of `M` by the `i`-th step of `piFiltration f S` has length
`∑ l, Nat.count (· ∈ S l) i`, when `#(S l) = ν l`. -/
private theorem length_quotient_piFiltration (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l)
    {S : κ → Finset ℕ} (hS : ∀ l, #(S l) = ν l) (i : ℕ) :
    Module.length A (M ⧸ (piFiltration f S).N i) = (∑ l, Nat.count (· ∈ S l) i : ℕ) := by
  refine (Submodule.Quotient.equiv _ _ f
    (Submodule.map_comap_eq_of_surjective f.surjective _)).length_eq.trans ?_
  rw [TauCeti.IsDiscreteValuationRing.length_quotient_pi_pow_maximalIdeal_smul_top]
  refine congrArg _ (sum_congr rfl fun l _ ↦ min_eq_left ?_)
  exact (Nat.count_le_card (p := (· ∈ S l)) (S l).finite_toSet i).trans_eq
    (by rw [finite_toSet_toFinset, hS l])

/-- **Demazure filtrations below the exact type.** Over a discrete valuation ring with maximal
ideal `𝔪`, a module `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l` carries a Demazure filtration of type `μ` if and only if
`μ` and `ν` have the same total and `∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for every `k`, that is,
when `μ` dominates `ν` (`Ideal.DemazureFiltration.nonempty_iff_dominates`). -/
theorem nonempty_iff_sum_min_le (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l) :
    Nonempty ((maximalIdeal A).DemazureFiltration μ M) ↔
      ∑ j, μ j = ∑ l, ν l ∧ ∀ k, ∑ j, min k (μ j) ≤ ∑ l, min k (ν l) := by
  classical
  refine ⟨fun ⟨F⟩ ↦ ⟨F.sum_eq f, F.sum_min_le f⟩, fun ⟨hsum, h⟩ ↦ ?_⟩
  -- A `0`-`1` matrix with rows `S l` of sizes `ν l` and columns of sizes `#{j | i < μ j}`.
  obtain ⟨S, hS, hcol⟩ := TauCeti.exists_finset_card_eq_card_filter_mem μ ν hsum h
  have hlen := length_quotient_piFiltration f hS
  refine ⟨ofLength (piFiltration f S) ?_ (fun i hi ↦ ?_) fun i ↦ ?_⟩
  · simp only [piFiltration, Nat.count_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul,
      Submodule.pi_top, Submodule.comap_top]
  · -- Past every part of `μ` the columns are empty, so every row `S l` lies below `i`.
    have hlt (l : κ) : Nat.count (· ∈ S l) i = ν l := by
      rw [Nat.count_eq_card_filter_range, filter_mem_eq_inter, ← hS l, inter_eq_right.2]
      refine fun a ha ↦ mem_range.2 ?_
      by_contra hai
      have h₀ : #{j | a < μ j} = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ ↦ by have := hi j; omega)
      rw [← hcol a, card_eq_zero, filter_eq_empty_iff] at h₀
      exact h₀ (mem_univ l) ha
    have hb (l : κ) : (maximalIdeal A ^ Nat.count (· ∈ S l) i • ⊤ :
        Submodule A (A ⧸ maximalIdeal A ^ ν l)) = ⊥ := by
      refine Submodule.le_annihilator_iff.1 ?_
      rw [hlt l, Submodule.annihilator_top]
      exact Ideal.annihilator_quotient.ge
    simp only [piFiltration, hb, Submodule.pi_univ_bot, Submodule.comap_bot, LinearEquiv.ker]
  · have h₁ := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
      ((piFiltration f S).mono i)
    rw [hlen, hlen] at h₁
    have h₂ : ∑ l, Nat.count (· ∈ S l) (i + 1) = ∑ l, Nat.count (· ∈ S l) i + #{j | i < μ j} := by
      simp_rw [Nat.count_succ, sum_add_distrib, ← hcol i, card_filter]
    rw [h₂, Nat.cast_add, add_comm] at h₁
    exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) h₁).symm

/-- **The image of the Demazure resolution at a geometric point.** Over a discrete valuation ring
with maximal ideal `𝔪`, let `μ` and `ν` be families of natural numbers with the same total `n`. The
module `M ≃ ∏ l, A ⧸ 𝔪 ^ ν l`, of length `n` and type `ν`, carries a Demazure filtration of type
`μ` exactly when the partition of `n` with parts the nonzero `μ j` dominates the one with parts the
nonzero `ν l`, that is, when the type of `M` is at most `μ` in the dominance order. -/
theorem nonempty_iff_dominates (f : M ≃ₗ[A] ∀ l, A ⧸ maximalIdeal A ^ ν l) {n : ℕ}
    (hμ : ∑ j, μ j = n) (hν : ∑ l, ν l = n) :
    Nonempty ((maximalIdeal A).DemazureFiltration μ M) ↔
      (Nat.Partition.ofSums n _ ((sum_eq_multiset_sum _ μ).symm.trans hμ)).Dominates
        (Nat.Partition.ofSums n _ ((sum_eq_multiset_sum _ ν).symm.trans hν)) := by
  rw [nonempty_iff_sum_min_le f, Nat.Partition.ofSums_dominates_ofSums_iff hμ hν, hμ, hν]
  exact and_iff_right rfl

end DemazureFiltration

end DiscreteValuationRing

end Ideal
