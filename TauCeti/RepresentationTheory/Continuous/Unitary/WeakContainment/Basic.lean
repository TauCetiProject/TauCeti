/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.RepresentationTheory.Continuous.AlmostInvariant
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Geometry.Convex.Cone.Basic
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.TwoVector
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.PositiveDefinite.Kernel.Finsupp
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.Modulus
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Weak containment of unitary representations

Let `σ` and `π` be unitary representations of a topological group `G`. Then `σ` is *weakly
contained* in `π`, written `σ ≺ π`, when every diagonal coefficient `g ↦ ⟪v, σ g v⟫` of `σ` is
approximated, uniformly on compact subsets of `G`, by finite sums of diagonal coefficients of `π`.
More generally `σ` is weakly contained in a family `(πᵢ)` when its coefficients are approximated by
finite sums of coefficients of members of the family; this is weak containment in the Hilbert
direct sum of the `πᵢ`. Containment implies weak containment, but not conversely: the trivial
representation of `ℤ` is weakly contained in the regular representation, which has no nonzero
invariant vector.

The definition makes sense for every representation on an inner product space. It is transitive and
invariant under unitary equivalence, and a Hilbert direct sum is weakly contained in a family
exactly when all of its summands are. Between unitary representations it can be tested on unit
vectors, with convex combinations of coefficients of unit vectors as approximants. It also suffices
to approximate the coefficients of vectors whose translates span a dense subspace. A unitary
representation of a locally compact group, or more generally of a compactly coherent one, that is
weakly contained in a family of strongly continuous representations is itself strongly continuous.

This is weak containment defined by coefficients. The relation
`TauCeti.CStarAction.CovariantRepresentation.IsWeaklyContained` on covariant pairs is defined
instead by the kernels of the integrated representations.

## Main declarations

* `ContRepresentation.diagonalCoeffSums`: the finite sums of diagonal coefficients of a family.
* `ContRepresentation.diagonalCoeffSums_congr` and
  `ContRepresentation.UnitarilyEquivalent.exists_sum_inner_apply_eq`: invariance of these sums under
  unitary equivalence.
* `ContRepresentation.WeaklyContainedInFamily` and `ContRepresentation.WeaklyContainedIn`: weak
  containment in a family and in a representation, with
  `ContRepresentation.weaklyContainedInFamily_iff` and `ContRepresentation.weaklyContainedIn_iff`
  spelling out the finite sums.
* `ContRepresentation.WeaklyEquivalent`: weak containment in both directions.
* `ContRepresentation.WeaklyContainedInFamily.trans`, `ContRepresentation.WeaklyContainedIn.trans`
  and `ContRepresentation.UnitarilyEquivalent.weaklyContainedIn_iff`: transitivity and invariance
  under unitary equivalence.
* `ContRepresentation.WeaklyEquivalent.weaklyContainedInFamily_iff` and
  `ContRepresentation.WeaklyEquivalent.weaklyContainedIn_iff`: invariance under weak equivalence.
* `ContRepresentation.hilbertSum_weaklyContainedIn_iff` and
  `ContRepresentation.weaklyContainedIn_hilbertSum_iff`: weak containment of and in a Hilbert
  direct sum.
* `ContRepresentation.withLpProd_weaklyContainedIn_iff`: weak containment of a Hilbert direct sum of
  two representations.
* `ContRepresentation.weaklyContainedIn_iff_convexHull`: the normalized convex form.
* `ContRepresentation.weaklyContainedIn_of_dense_span`: it suffices to approximate the coefficients
  of vectors whose translates span a dense subspace.
* `ContIntertwiningMap.weaklyContainedIn_of_injective` and
  `ContRepresentation.IsTopologicallyIrreducible.weaklyContainedIn_of_ne_zero`: a unitary
  representation with an injective intertwining map to `π`, or a topologically irreducible one with
  a nonzero intertwining map to `π`, is weakly contained in `π`.
* `ContRepresentation.WeaklyContainedInFamily.continuous_apply` and
  `ContRepresentation.WeaklyContainedIn.continuous_apply`: strong continuity passes to weakly
  contained unitary representations.
* `ContRepresentation.HasAlmostInvariantVectors.trivial_weaklyContainedIn`: over a discrete group,
  a representation with almost invariant vectors weakly contains the trivial representation.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix F.1: Definition F.1.1,
  Remark F.1.2 and Lemma F.1.3.
-/

public section

open TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace ContRepresentation

variable {𝕜 G ι κ V W X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  {K : κ → Type*} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace 𝕜 (K j)]

section Monoid

variable [Monoid G]

/-! ### Finite sums of diagonal coefficients -/

/-- The finite sums of diagonal coefficients `g ↦ ⟪w, π i g w⟫` of members of a family of
representations, as an additive submonoid of the functions on `G`. -/
def diagonalCoeffSums (π : ∀ i, ContRepresentation 𝕜 G (H i)) : AddSubmonoid (G → 𝕜) :=
  .closure (Set.range fun p : Σ i, H i ↦ fun g ↦ ⟪p.2, π p.1 g p.2⟫_𝕜)

variable {σ : ContRepresentation 𝕜 G V} {π : ∀ i, ContRepresentation 𝕜 G (H i)}
  {ρ : ∀ j, ContRepresentation 𝕜 G (K j)}

/-- A diagonal coefficient of a member of a family is a finite sum of diagonal coefficients. -/
theorem inner_apply_mem_diagonalCoeffSums (π : ∀ i, ContRepresentation 𝕜 G (H i)) (i : ι)
    (w : H i) : (fun g ↦ ⟪w, π i g w⟫_𝕜) ∈ diagonalCoeffSums π :=
  AddSubmonoid.subset_closure ⟨⟨i, w⟩, rfl⟩

/-- The finite sums of diagonal coefficients of a family lie in an additive submonoid exactly when
every diagonal coefficient does. -/
theorem diagonalCoeffSums_le_iff {S : AddSubmonoid (G → 𝕜)} :
    diagonalCoeffSums π ≤ S ↔ ∀ i (w : H i), (fun g ↦ ⟪w, π i g w⟫_𝕜) ∈ S := by
  rw [diagonalCoeffSums, AddSubmonoid.closure_le, Set.range_subset_iff]
  exact Sigma.forall

/-- The elements of `ContRepresentation.diagonalCoeffSums` are the sums of the diagonal coefficients
of finitely many vectors of members of the family. -/
theorem mem_diagonalCoeffSums_iff {ψ : G → 𝕜} :
    ψ ∈ diagonalCoeffSums π ↔ ∃ (n : ℕ) (w : Fin n → Σ i, H i),
      ∀ g, ψ g = ∑ j, ⟪(w j).2, π (w j).1 g (w j).2⟫_𝕜 := by
  refine ⟨fun hψ ↦ ?_, fun ⟨n, w, hw⟩ ↦ ?_⟩
  · induction hψ using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨p, rfl⟩ := h
      exact ⟨1, fun _ ↦ p, by simp⟩
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨m, u, hu⟩ := h₁
      obtain ⟨n, w, hw⟩ := h₂
      exact ⟨m + n, Fin.append u w, fun g ↦ by
        rw [Pi.add_apply, hu, hw, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
        · rw [Fin.append_left]
        · rw [Fin.append_right]⟩
  · have : ψ = ∑ j, fun g ↦ ⟪(w j).2, π (w j).1 g (w j).2⟫_𝕜 := by
      ext g
      simp [hw]
    exact this ▸ sum_mem fun j _ ↦ inner_apply_mem_diagonalCoeffSums π (w j).1 (w j).2

/-- Scaling a vector by a real number `r` scales its diagonal coefficient by `r ^ 2`. -/
private theorem inner_ofReal_smul_apply (σ : ContRepresentation 𝕜 G V) (r : ℝ) (v : V) :
    (fun g ↦ ⟪(r : 𝕜) • v, σ g ((r : 𝕜) • v)⟫_𝕜) = r ^ 2 • fun g ↦ ⟪v, σ g v⟫_𝕜 := by
  ext g
  simp [inner_smul_left, inner_smul_right, RCLike.real_smul_eq_coe_mul, sq, mul_assoc]

/-- The finite sums of diagonal coefficients are closed under nonnegative real multiples. -/
theorem smul_mem_diagonalCoeffSums {ψ : G → 𝕜} (hψ : ψ ∈ diagonalCoeffSums π) {r : ℝ}
    (hr : 0 ≤ r) : r • ψ ∈ diagonalCoeffSums π := by
  refine (diagonalCoeffSums_le_iff (S := (diagonalCoeffSums π).comap
    (DistribSMul.toAddMonoidHom (G → 𝕜) r))).2 (fun i w ↦ ?_) hψ
  have h := inner_apply_mem_diagonalCoeffSums π i ((√r : 𝕜) • w)
  rwa [inner_ofReal_smul_apply, Real.sq_sqrt hr] at h

/-- Families of unitarily equivalent representations have the same finite sums of diagonal
coefficients. -/
theorem diagonalCoeffSums_congr {H' : ι → Type*} [∀ i, NormedAddCommGroup (H' i)]
    [∀ i, InnerProductSpace 𝕜 (H' i)] {π' : ∀ i, ContRepresentation 𝕜 G (H' i)}
    (h : ∀ i, (π i).UnitarilyEquivalent (π' i)) : diagonalCoeffSums π = diagonalCoeffSums π' := by
  refine le_antisymm (diagonalCoeffSums_le_iff.2 fun i w ↦ ?_)
    (diagonalCoeffSums_le_iff.2 fun i w ↦ ?_)
  · obtain ⟨w', -, hw'⟩ := (h i).exists_norm_eq_and_inner_eq w
    exact funext hw' ▸ inner_apply_mem_diagonalCoeffSums π' i w'
  · obtain ⟨w', -, hw'⟩ := (h i).symm.exists_norm_eq_and_inner_eq w
    exact funext hw' ▸ inner_apply_mem_diagonalCoeffSums π i w'

/-- Unitarily equivalent representations have the same finite sums of diagonal coefficients, written
out: every such sum of `σ` is such a sum of `τ`, with the same index type. -/
theorem UnitarilyEquivalent.exists_sum_inner_apply_eq [Fintype κ] {τ : ContRepresentation 𝕜 G W}
    (h : σ.UnitarilyEquivalent τ) (v : κ → V) :
    ∃ w : κ → W, ∀ g, ∑ j, ⟪w j, τ g (w j)⟫_𝕜 = ∑ j, ⟪v j, σ g (v j)⟫_𝕜 := by
  choose f _ hf using h.exists_norm_eq_and_inner_eq
  exact ⟨f ∘ v, fun g ↦ by simp only [Function.comp_apply, hf]⟩

/-- The finite sums of diagonal coefficients of strongly continuous representations are
continuous. -/
theorem continuous_of_mem_diagonalCoeffSums [TopologicalSpace G]
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w) {ψ : G → 𝕜} (hψ : ψ ∈ diagonalCoeffSums π) :
    Continuous ψ := by
  obtain ⟨n, w, hw⟩ := mem_diagonalCoeffSums_iff.1 hψ
  rw [funext hw]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.inner (hπ _ _)

/-! ### Weak containment -/

variable [TopologicalSpace G]

/-- A representation `σ` is **weakly contained in a family** `(πᵢ)` of representations when each of
its diagonal coefficients `g ↦ ⟪v, σ g v⟫` is approximated, uniformly on every compact set, by
finite sums of diagonal coefficients of members of the family. -/
def WeaklyContainedInFamily (σ : ContRepresentation 𝕜 G V)
    (π : ∀ i, ContRepresentation 𝕜 G (H i)) : Prop :=
  ∀ v : V, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
    ∃ ψ ∈ diagonalCoeffSums π, ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ψ g‖ < ε

/-- A representation `σ` is **weakly contained** in a representation `π`, `σ ≺ π`, when each
diagonal coefficient `g ↦ ⟪v, σ g v⟫` is approximated, uniformly on every compact set, by finite
sums of diagonal coefficients of `π` (`ContRepresentation.weaklyContainedIn_iff`). This is weak
containment in the family with the single member `π`. -/
def WeaklyContainedIn (σ : ContRepresentation 𝕜 G V) (π : ContRepresentation 𝕜 G W) : Prop :=
  σ.WeaklyContainedInFamily fun _ : Unit ↦ π

variable {τ : ContRepresentation 𝕜 G W} {υ : ContRepresentation 𝕜 G X}

/-- The definition of weak containment in a family. -/
theorem weaklyContainedInFamily_def :
    σ.WeaklyContainedInFamily π ↔ ∀ v : V, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ diagonalCoeffSums π, ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ψ g‖ < ε :=
  Iff.rfl

/-- Weak containment in a representation is weak containment in the family with one member. -/
theorem weaklyContainedIn_iff_family :
    σ.WeaklyContainedIn τ ↔ σ.WeaklyContainedInFamily fun _ : Unit ↦ τ :=
  Iff.rfl

/-- Membership in the closure of the finite sums of diagonal coefficients, in terms of norms. -/
private theorem mem_closureOnCompacts_diagonalCoeffSums_iff {φ : G → 𝕜} :
    φ ∈ (diagonalCoeffSums π).closureOnCompacts ↔ ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ diagonalCoeffSums π, ∀ g ∈ Q, ‖φ g - ψ g‖ < ε := by
  simp only [AddSubmonoid.mem_closureOnCompacts, mem_closureOnCompacts_iff, dist_eq_norm,
    SetLike.mem_coe]

/-- Weak containment in a family means that the diagonal coefficients of `σ` lie in the closure of
the finite sums of diagonal coefficients of the family, for uniform convergence on compact sets. -/
theorem weaklyContainedInFamily_iff_mem_closureOnCompacts :
    σ.WeaklyContainedInFamily π ↔
      ∀ v : V, (fun g ↦ ⟪v, σ g v⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts :=
  weaklyContainedInFamily_def.trans <|
    forall_congr' fun _ ↦ mem_closureOnCompacts_diagonalCoeffSums_iff.symm

/-- Weak containment in a family, with the finite sums of coefficients written out. -/
theorem weaklyContainedInFamily_iff :
    σ.WeaklyContainedInFamily π ↔ ∀ v : V, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → Σ i, H i),
        ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ∑ j, ⟪(w j).2, π (w j).1 g (w j).2⟫_𝕜‖ < ε := by
  refine forall₅_congr fun v Q _ ε _ ↦ ⟨fun ⟨ψ, hψ, h⟩ ↦ ?_, fun ⟨n, w, h⟩ ↦
    ⟨_, mem_diagonalCoeffSums_iff.2 ⟨n, w, fun _ ↦ rfl⟩, h⟩⟩
  obtain ⟨n, w, hw⟩ := mem_diagonalCoeffSums_iff.1 hψ
  exact ⟨n, w, by simpa only [← hw] using h⟩

/-- Weak containment, with the finite sums of coefficients written out. -/
theorem weaklyContainedIn_iff :
    σ.WeaklyContainedIn τ ↔ ∀ v : V, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → W), ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ∑ j, ⟪w j, τ g (w j)⟫_𝕜‖ < ε := by
  rw [weaklyContainedIn_iff_family, weaklyContainedInFamily_iff]
  exact forall₅_congr fun v Q _ ε _ ↦ ⟨fun ⟨n, w, h⟩ ↦ ⟨n, fun j ↦ (w j).2, h⟩,
    fun ⟨n, w, h⟩ ↦ ⟨n, fun j ↦ ⟨(), w j⟩, h⟩⟩

/-! ### The functions approximable by sums of coefficients

A function on `G` is *approximable* below when it lies in `(diagonalCoeffSums π).closureOnCompacts`,
that is, when it is approximated, uniformly on compact sets, by finite sums of diagonal
coefficients of the family `π`. -/

/-- A function approximated uniformly on compact sets by approximable functions is approximable. -/
private theorem mem_closureOnCompacts_of_forall_exists {φ : G → 𝕜}
    (h : ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ (diagonalCoeffSums π).closureOnCompacts,
      ∀ g ∈ Q, ‖φ g - ψ g‖ < ε) : φ ∈ (diagonalCoeffSums π).closureOnCompacts := by
  rw [← AddSubmonoid.closureOnCompacts_closureOnCompacts, AddSubmonoid.mem_closureOnCompacts,
    mem_closureOnCompacts_iff]
  exact fun Q hQ ε hε ↦ by simpa only [dist_eq_norm, SetLike.mem_coe] using h Q hQ ε hε

/-- The vectors of a unitary representation with approximable coefficients form a closed set. -/
private theorem isClosed_setOf_inner_apply_mem_closureOnCompacts (hσ : σ.IsUnitary) :
    IsClosed {v : V | (fun g ↦ ⟪v, σ g v⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts} := by
  refine isClosed_of_closure_subset fun v hv ↦
    mem_closureOnCompacts_of_forall_exists fun Q _ ε hε ↦ ?_
  have hcont : Filter.Tendsto (fun w ↦ 1 * ‖v - w‖ * (‖v‖ + ‖w‖)) (nhds v) (nhds 0) := by
    have : Continuous fun w ↦ 1 * ‖v - w‖ * (‖v‖ + ‖w‖) := by fun_prop
    simpa using this.tendsto v
  obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 hv _ (hcont.eventually (gt_mem_nhds hε))
  refine ⟨_, hwA, fun g _ ↦ lt_of_le_of_lt ?_ hw⟩
  exact (σ g).toLinearMap.norm_inner_map_sub_inner_map_le (c := 1) (by simp [hσ.norm_map]) v w

/-! ### Reflexivity, transitivity and summands -/

/-- A representation each of whose coefficients is a coefficient of a member of a family is weakly
contained in the family. -/
private theorem weaklyContainedInFamily_of_forall_exists
    (h : ∀ v, ∃ i, ∃ w : H i, ∀ g, ⟪w, π i g w⟫_𝕜 = ⟪v, σ g v⟫_𝕜) :
    σ.WeaklyContainedInFamily π := weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦ by
  obtain ⟨i, w, hw⟩ := h v
  exact funext hw ▸ AddSubmonoid.le_closureOnCompacts _ (inner_apply_mem_diagonalCoeffSums π i w)

/-- Every member of a family is weakly contained in the family. -/
theorem weaklyContainedInFamily_self (π : ∀ i, ContRepresentation 𝕜 G (H i)) (i : ι) :
    (π i).WeaklyContainedInFamily π :=
  weaklyContainedInFamily_of_forall_exists fun w ↦ ⟨i, w, fun _ ↦ rfl⟩

/-- **Weak containment is transitive**: a representation weakly contained in a family, each member
of which is weakly contained in a second family, is weakly contained in the second family. -/
theorem WeaklyContainedInFamily.trans (h : σ.WeaklyContainedInFamily π)
    (h' : ∀ i, (π i).WeaklyContainedInFamily ρ) : σ.WeaklyContainedInFamily ρ :=
  weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦
    mem_closureOnCompacts_of_forall_exists fun Q hQ ε hε ↦
      let ⟨ψ, hψ, hψQ⟩ := h v Q hQ ε hε
      ⟨ψ, diagonalCoeffSums_le_iff.2
        (fun i w ↦ weaklyContainedInFamily_iff_mem_closureOnCompacts.1 (h' i) w) hψ, hψQ⟩

namespace WeaklyContainedIn

/-- Weak containment is reflexive. -/
@[refl]
protected theorem refl (σ : ContRepresentation 𝕜 G V) : σ.WeaklyContainedIn σ :=
  weaklyContainedInFamily_self (fun _ : Unit ↦ σ) ()

/-- Weak containment is transitive. -/
@[trans]
protected theorem trans (h : σ.WeaklyContainedIn τ) (h' : τ.WeaklyContainedIn υ) :
    σ.WeaklyContainedIn υ :=
  WeaklyContainedInFamily.trans h fun _ ↦ h'

/-- A representation weakly contained in a member of a family is weakly contained in the family. -/
theorem weaklyContainedInFamily {i : ι} (h : σ.WeaklyContainedIn (π i)) :
    σ.WeaklyContainedInFamily π :=
  WeaklyContainedInFamily.trans h fun _ ↦ weaklyContainedInFamily_self π i

/-- A representation weakly contained in one weakly contained in a family is weakly contained in the
family. -/
theorem trans_family (h : σ.WeaklyContainedIn τ) (h' : τ.WeaklyContainedInFamily π) :
    σ.WeaklyContainedInFamily π :=
  WeaklyContainedInFamily.trans h fun _ ↦ h'

end WeaklyContainedIn

/-- Unitarily equivalent representations are weakly contained in each other. -/
theorem UnitarilyEquivalent.weaklyContainedIn (h : σ.UnitarilyEquivalent τ) :
    σ.WeaklyContainedIn τ :=
  weaklyContainedInFamily_of_forall_exists fun v ↦
    let ⟨w, _, hw⟩ := h.exists_norm_eq_and_inner_eq v
    ⟨(), w, hw⟩

/-- The restriction of a representation to an invariant subspace is weakly contained in it. -/
theorem subrepresentation_weaklyContainedIn (σ : ContRepresentation 𝕜 G V) (S : Submodule 𝕜 V)
    (hS : ∀ g, ∀ v ∈ S, σ g v ∈ S) : (subrepresentation σ S hS).WeaklyContainedIn σ :=
  weaklyContainedInFamily_of_forall_exists fun v ↦ ⟨(), v, fun g ↦ by
    rw [Submodule.coe_inner, coe_subrepresentation_apply]⟩

/-- The first summand of a Hilbert direct sum of two representations is weakly contained in it. -/
theorem weaklyContainedIn_withLpProd_left (σ : ContRepresentation 𝕜 G V)
    (τ : ContRepresentation 𝕜 G W) : σ.WeaklyContainedIn (σ.withLpProd 2 τ) :=
  weaklyContainedInFamily_of_forall_exists fun v ↦
    ⟨(), WithLp.toLp 2 (v, 0), fun g ↦ by simp [WithLp.prod_inner_apply]⟩

/-- The second summand of a Hilbert direct sum of two representations is weakly contained in it. -/
theorem weaklyContainedIn_withLpProd_right (σ : ContRepresentation 𝕜 G V)
    (τ : ContRepresentation 𝕜 G W) : τ.WeaklyContainedIn (σ.withLpProd 2 τ) :=
  weaklyContainedInFamily_of_forall_exists fun w ↦
    ⟨(), WithLp.toLp 2 (0, w), fun g ↦ by simp [WithLp.prod_inner_apply]⟩

/-- **Weak containment of a Hilbert direct sum of two representations.** It is weakly contained in a
family exactly when both summands are. -/
@[simp]
theorem withLpProd_weaklyContainedInFamily_iff :
    (σ.withLpProd 2 τ).WeaklyContainedInFamily π ↔
      σ.WeaklyContainedInFamily π ∧ τ.WeaklyContainedInFamily π := by
  refine ⟨fun h ↦ ⟨(weaklyContainedIn_withLpProd_left σ τ).trans_family h,
    (weaklyContainedIn_withLpProd_right σ τ).trans_family h⟩, fun ⟨hσ, hτ⟩ ↦
      weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun x ↦ ?_⟩
  -- the coefficient of `x` is the sum of the coefficients of its components
  have : (fun g ↦ ⟪x, σ.withLpProd 2 τ g x⟫_𝕜) =
      (fun g ↦ ⟪x.fst, σ g x.fst⟫_𝕜) + fun g ↦ ⟪x.snd, τ g x.snd⟫_𝕜 := by
    ext g
    simp [WithLp.prod_inner_apply]
  exact this ▸ add_mem (weaklyContainedInFamily_iff_mem_closureOnCompacts.1 hσ x.fst)
    (weaklyContainedInFamily_iff_mem_closureOnCompacts.1 hτ x.snd)

/-- A Hilbert direct sum of two representations is weakly contained in a representation exactly when
both summands are. -/
@[simp]
theorem withLpProd_weaklyContainedIn_iff :
    (σ.withLpProd 2 τ).WeaklyContainedIn υ ↔ σ.WeaklyContainedIn υ ∧ τ.WeaklyContainedIn υ :=
  withLpProd_weaklyContainedInFamily_iff

/-- A representation on the zero space is weakly contained in every family, even the empty one. -/
theorem weaklyContainedInFamily_of_subsingleton [Subsingleton V] (σ : ContRepresentation 𝕜 G V)
    (π : ∀ i, ContRepresentation 𝕜 G (H i)) : σ.WeaklyContainedInFamily π := by
  refine weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦ ?_
  have : (fun g ↦ ⟪v, σ g v⟫_𝕜) = 0 := by
    ext g
    simp [Subsingleton.elim v 0]
  exact this ▸ zero_mem (diagonalCoeffSums π).closureOnCompacts

/-- A representation on the zero space is weakly contained in every representation. -/
theorem weaklyContainedIn_of_subsingleton [Subsingleton V] (σ : ContRepresentation 𝕜 G V)
    (τ : ContRepresentation 𝕜 G W) : σ.WeaklyContainedIn τ :=
  weaklyContainedInFamily_of_subsingleton σ _

/-- A family that weakly contains a representation on a nonzero space has a member on a nonzero
space. -/
theorem WeaklyContainedInFamily.exists_nontrivial [Nontrivial V]
    (h : σ.WeaklyContainedInFamily π) : ∃ i, Nontrivial (H i) := by
  by_contra! hH
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ, hψ1⟩ := h v {1} isCompact_singleton (‖v‖ ^ 2) (by positivity)
  have hψ0 : ψ = 0 := AddSubmonoid.mem_bot.1 <| diagonalCoeffSums_le_iff.2 (fun i w ↦ by
    have := hH i
    rw [AddSubmonoid.mem_bot]
    ext g
    simp [Subsingleton.elim w 0]) hψ
  simpa [hψ0, inner_self_eq_norm_sq_to_K] using hψ1 1 rfl

/-- A representation that weakly contains a representation on a nonzero space acts on a nonzero
space. -/
theorem WeaklyContainedIn.nontrivial [Nontrivial V] (h : σ.WeaklyContainedIn τ) : Nontrivial W :=
  let ⟨_, h⟩ := WeaklyContainedInFamily.exists_nontrivial h
  h

/-- Over a discrete group, a representation with almost invariant vectors weakly contains the
trivial representation. -/
theorem HasAlmostInvariantVectors.trivial_weaklyContainedIn [DiscreteTopology G]
    (h : τ.HasAlmostInvariantVectors) : (trivial 𝕜 G 𝕜).WeaklyContainedIn τ := by
  refine weaklyContainedIn_iff_family.2 <|
    weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun c ↦ ?_
  -- the coefficient of `c` is `‖c‖ ^ 2` times the constant function `1`
  refine mem_closureOnCompacts_of_forall_exists fun Q hQ ε hε ↦ ?_
  obtain ⟨w, hw, hwQ⟩ := (hasAlmostInvariantVectors_def τ).1 h
    (isCompact_iff_finite.1 hQ).toFinset (ε / (‖c‖ ^ 2 + 1)) (by positivity)
  refine ⟨_, AddSubmonoid.le_closureOnCompacts _ (smul_mem_diagonalCoeffSums
    (inner_apply_mem_diagonalCoeffSums (fun _ : Unit ↦ τ) () w) (sq_nonneg ‖c‖)), fun g hg ↦ ?_⟩
  have h1 := (norm_inner_sub_one_le (𝕜 := 𝕜) hw (τ g w)).trans_lt (hwQ g (by simpa using hg))
  have h2 : ⟪c, trivial 𝕜 G 𝕜 g c⟫_𝕜 - (‖c‖ ^ 2 • fun g ↦ ⟪w, τ g w⟫_𝕜) g =
      ((‖c‖ ^ 2 : ℝ) : 𝕜) * -(⟪w, τ g w⟫_𝕜 - 1) := by
    simp only [trivial_apply, inner_self_eq_norm_sq_to_K, Pi.smul_apply,
      RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  rw [h2, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith [norm_nonneg (⟪w, τ g w⟫_𝕜 - 1)]

/-! ### Weak equivalence -/

/-- Two representations are **weakly equivalent** when each is weakly contained in the other. -/
def WeaklyEquivalent (σ : ContRepresentation 𝕜 G V) (τ : ContRepresentation 𝕜 G W) : Prop :=
  σ.WeaklyContainedIn τ ∧ τ.WeaklyContainedIn σ

/-- Weak equivalence is weak containment in both directions. -/
theorem weaklyEquivalent_iff :
    σ.WeaklyEquivalent τ ↔ σ.WeaklyContainedIn τ ∧ τ.WeaklyContainedIn σ :=
  Iff.rfl

namespace WeaklyEquivalent

/-- Weak equivalence is reflexive. -/
@[refl]
protected theorem refl (σ : ContRepresentation 𝕜 G V) : σ.WeaklyEquivalent σ :=
  ⟨.refl σ, .refl σ⟩

/-- Weak equivalence is symmetric. -/
@[symm]
protected theorem symm (h : σ.WeaklyEquivalent τ) : τ.WeaklyEquivalent σ :=
  ⟨h.2, h.1⟩

/-- Weak equivalence is transitive. -/
@[trans]
protected theorem trans (h : σ.WeaklyEquivalent τ) (h' : τ.WeaklyEquivalent υ) :
    σ.WeaklyEquivalent υ :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- **Weak containment in a family is invariant under weak equivalence** of the representation and
of the members of the family. -/
theorem weaklyContainedInFamily_iff {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V']
    {H' : ι → Type*} [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
    {σ' : ContRepresentation 𝕜 G V'} {π' : ∀ i, ContRepresentation 𝕜 G (H' i)}
    (h : σ.WeaklyEquivalent σ') (h' : ∀ i, (π i).WeaklyEquivalent (π' i)) :
    σ.WeaklyContainedInFamily π ↔ σ'.WeaklyContainedInFamily π' :=
  ⟨fun hσ ↦ (h.2.trans_family hσ).trans fun i ↦ (h' i).1.weaklyContainedInFamily,
    fun hσ' ↦ (h.1.trans_family hσ').trans fun i ↦ (h' i).2.weaklyContainedInFamily⟩

/-- **Weak containment is invariant under weak equivalence** in both variables. -/
theorem weaklyContainedIn_iff {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V']
    [NormedAddCommGroup W'] [InnerProductSpace 𝕜 W'] {σ' : ContRepresentation 𝕜 G V'}
    {τ' : ContRepresentation 𝕜 G W'} (h : σ.WeaklyEquivalent σ') (h' : τ.WeaklyEquivalent τ') :
    σ.WeaklyContainedIn τ ↔ σ'.WeaklyContainedIn τ' :=
  h.weaklyContainedInFamily_iff fun _ ↦ h'

end WeaklyEquivalent

/-- Unitarily equivalent representations are weakly equivalent. -/
theorem UnitarilyEquivalent.weaklyEquivalent (h : σ.UnitarilyEquivalent τ) :
    σ.WeaklyEquivalent τ :=
  ⟨h.weaklyContainedIn, h.symm.weaklyContainedIn⟩

/-- **Weak containment in a family is invariant under unitary equivalence** of the representation
and of the members of the family. -/
theorem UnitarilyEquivalent.weaklyContainedInFamily_iff {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace 𝕜 V'] {H' : ι → Type*} [∀ i, NormedAddCommGroup (H' i)]
    [∀ i, InnerProductSpace 𝕜 (H' i)] {σ' : ContRepresentation 𝕜 G V'}
    {π' : ∀ i, ContRepresentation 𝕜 G (H' i)} (h : σ.UnitarilyEquivalent σ')
    (h' : ∀ i, (π i).UnitarilyEquivalent (π' i)) :
    σ.WeaklyContainedInFamily π ↔ σ'.WeaklyContainedInFamily π' :=
  h.weaklyEquivalent.weaklyContainedInFamily_iff fun i ↦ (h' i).weaklyEquivalent

/-- **Weak containment is invariant under unitary equivalence** in both variables. -/
theorem UnitarilyEquivalent.weaklyContainedIn_iff {V' W' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace 𝕜 V'] [NormedAddCommGroup W'] [InnerProductSpace 𝕜 W']
    {σ' : ContRepresentation 𝕜 G V'} {τ' : ContRepresentation 𝕜 G W'}
    (h : σ.UnitarilyEquivalent σ') (h' : τ.UnitarilyEquivalent τ') :
    σ.WeaklyContainedIn τ ↔ σ'.WeaklyContainedIn τ' :=
  h.weaklyContainedInFamily_iff fun _ ↦ h'

/-! ### Hilbert direct sums -/

/-- Each summand is weakly contained in a Hilbert direct sum. -/
theorem weaklyContainedIn_hilbertSum (hπ : ∀ i, (π i).IsUnitary) (i : ι) :
    (π i).WeaklyContainedIn (hilbertSum π hπ) := by
  classical
  exact weaklyContainedInFamily_of_forall_exists fun w ↦ ⟨(), lp.single 2 i w, fun g ↦ by
    rw [hilbertSum_apply_single, lp.inner_single_left, lp.single_apply_self]⟩

/-- **Weak containment of a Hilbert direct sum.** A Hilbert direct sum of unitary representations is
weakly contained in a family exactly when each summand is. -/
@[simp]
theorem hilbertSum_weaklyContainedInFamily_iff (hπ : ∀ i, (π i).IsUnitary) :
    (hilbertSum π hπ).WeaklyContainedInFamily ρ ↔ ∀ i, (π i).WeaklyContainedInFamily ρ := by
  classical
  refine ⟨fun h i ↦ (weaklyContainedIn_hilbertSum hπ i).trans_family h, fun h ↦
    weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun f ↦ ?_⟩
  -- `f` is the limit of its finite partial sums, whose coefficients are sums of coefficients
  refine (isClosed_setOf_inner_apply_mem_closureOnCompacts
    (isUnitary_hilbertSum π hπ)).mem_of_tendsto (lp.hasSum_single (by simp) f)
      (.of_forall fun s ↦ ?_)
  have : (fun g ↦ ⟪∑ i ∈ s, lp.single 2 i (f i),
      hilbertSum π hπ g (∑ i ∈ s, lp.single 2 i (f i))⟫_𝕜) =
      ∑ i ∈ s, fun g ↦ ⟪f i, π i g (f i)⟫_𝕜 := by
    ext g
    rw [inner_sum_single_hilbertSum_apply, Finset.sum_apply]
  rw [Set.mem_ofPred_eq, this]
  exact sum_mem fun i _ ↦ weaklyContainedInFamily_iff_mem_closureOnCompacts.1 (h i) (f i)

/-- A Hilbert direct sum of unitary representations is weakly contained in a representation exactly
when each summand is. -/
@[simp]
theorem hilbertSum_weaklyContainedIn_iff (hπ : ∀ i, (π i).IsUnitary) :
    (hilbertSum π hπ).WeaklyContainedIn τ ↔ ∀ i, (π i).WeaklyContainedIn τ :=
  hilbertSum_weaklyContainedInFamily_iff hπ

/-- **Weak containment in a Hilbert direct sum** of unitary representations is weak containment in
the family of its summands. -/
@[simp]
theorem weaklyContainedIn_hilbertSum_iff (hπ : ∀ i, (π i).IsUnitary) :
    σ.WeaklyContainedIn (hilbertSum π hπ) ↔ σ.WeaklyContainedInFamily π :=
  ⟨fun h ↦ h.trans_family ((hilbertSum_weaklyContainedInFamily_iff hπ).2
      (weaklyContainedInFamily_self π)),
    fun h ↦ WeaklyContainedInFamily.trans h (weaklyContainedIn_hilbertSum hπ)⟩

/-! ### The normalized convex form -/

omit [TopologicalSpace G] in
/-- A finite sum of diagonal coefficients is zero or a positive multiple of a convex combination of
coefficients of unit vectors. -/
private theorem eq_zero_or_exists_eq_smul {ψ : G → 𝕜} (hψ : ψ ∈ diagonalCoeffSums π) :
    ψ = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ χ ∈ convexHull ℝ
      {χ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = χ}, ψ = r • χ := by
  set N : Set (G → 𝕜) := {χ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = χ}
  -- the nonzero sums lie in the convex cone generated by the coefficients of unit vectors
  suffices h : ψ = 0 ∨ ψ ∈ ConvexCone.hull ℝ (convexHull ℝ N) by
    refine h.imp_right fun h ↦ ?_
    obtain ⟨r, hr, χ, hχ, rfl⟩ := (ConvexCone.mem_hull_of_convex (convex_convexHull ℝ N)).1 h
    exact ⟨r, hr, χ, hχ, rfl⟩
  induction hψ using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨⟨i, w⟩, rfl⟩ := h
    rcases eq_or_ne w 0 with rfl | hw
    · exact .inl (by ext g; simp)
    · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have hmem := (ConvexCone.hull ℝ (convexHull ℝ N)).smul_mem (c := ‖w‖ ^ 2) (by positivity)
        (ConvexCone.subset_hull (subset_convexHull ℝ N
          ⟨i, ((‖w‖⁻¹ : ℝ) : 𝕜) • w, by simp [norm_smul, hw'], rfl⟩))
      rw [inner_ofReal_smul_apply, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hw'),
        one_smul] at hmem
      exact .inr hmem
  | zero => exact .inl rfl
  | add _ _ _ _ h₁ h₂ =>
    rcases h₁ with rfl | h₁
    · simpa using h₂
    rcases h₂ with rfl | h₂
    · exact .inr (by simpa using h₁)
    exact .inr (add_mem h₁ h₂)

omit [TopologicalSpace G] in
/-- A convex combination of coefficients of unit vectors of unitary representations is bounded by
`1` and takes the value `1` at the identity. -/
private theorem apply_one_eq_one_and_norm_apply_le_one (hπ : ∀ i, (π i).IsUnitary) {χ : G → 𝕜}
    (hχ : χ ∈ convexHull ℝ
      {χ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = χ}) :
    χ 1 = 1 ∧ ∀ g, ‖χ g‖ ≤ 1 := by
  refine convexHull_min (t := {χ : G → 𝕜 | χ 1 = 1 ∧ ∀ g, ‖χ g‖ ≤ 1}) ?_ ?_ hχ
  · rintro _ ⟨i, w, hw, rfl⟩
    refine ⟨by simp [inner_self_eq_norm_sq_to_K, hw], fun g ↦ ?_⟩
    simpa [(hπ i).norm_map, hw] using norm_inner_le_norm (𝕜 := 𝕜) w (π i g w)
  · rintro χ₁ ⟨h₁, h₁'⟩ χ₂ ⟨h₂, h₂'⟩ a b ha hb hab
    refine ⟨by simp [h₁, h₂, ← add_smul, hab], fun g ↦ ?_⟩
    calc ‖a • χ₁ g + b • χ₂ g‖ ≤ a * ‖χ₁ g‖ + b * ‖χ₂ g‖ :=
          (norm_add_le _ _).trans_eq (by simp [norm_smul, abs_of_nonneg, ha, hb])
      _ ≤ a * 1 + b * 1 := by gcongr <;> [exact h₁' g; exact h₂' g]
      _ = 1 := by rw [mul_one, mul_one, hab]

omit [TopologicalSpace G] in
/-- Convex combinations of coefficients of unit vectors are finite sums of coefficients. -/
private theorem convexHull_subset_diagonalCoeffSums :
    convexHull ℝ {χ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = χ} ⊆
      diagonalCoeffSums π := by
  refine convexHull_min ?_ fun χ₁ h₁ χ₂ h₂ a b ha hb _ ↦
    add_mem (smul_mem_diagonalCoeffSums h₁ ha) (smul_mem_diagonalCoeffSums h₂ hb)
  rintro _ ⟨i, w, -, rfl⟩
  exact inner_apply_mem_diagonalCoeffSums π i w

/-- The coefficient of a unit vector of a representation weakly contained in a family of unitary
representations is approximated by convex combinations of coefficients of unit vectors. -/
private theorem WeaklyContainedInFamily.exists_mem_convexHull (h : σ.WeaklyContainedInFamily π)
    (hπ : ∀ i, (π i).IsUnitary) {v : V} (hv : ‖v‖ = 1) {Q : Set G} (hQ : IsCompact Q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ χ ∈ convexHull ℝ {χ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = χ},
      ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - χ g‖ < ε := by
  -- approximate on `Q ∪ {1}` by `r • χ`; comparison at `1` shows that `r` is close to `1`
  obtain ⟨ψ, hψ, hψQ⟩ := h v (insert 1 Q) (hQ.insert 1) (min (ε / 2) 1) (by positivity)
  have h1 := hψQ 1 (Set.mem_insert 1 Q)
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one,
    one_pow] at h1
  rcases eq_zero_or_exists_eq_smul hψ with rfl | ⟨r, _, χ, hχ, rfl⟩
  · simp at h1
  obtain ⟨hχ1, hχ'⟩ := apply_one_eq_one_and_norm_apply_le_one hπ hχ
  refine ⟨χ, hχ, fun g hg ↦ ?_⟩
  have hr1 : |1 - r| < ε / 2 := by
    have : ‖((1 - r : ℝ) : 𝕜)‖ < min (ε / 2) 1 := by
      simpa [hχ1, RCLike.real_smul_eq_coe_mul] using h1
    rw [RCLike.norm_ofReal] at this
    exact this.trans_le (min_le_left _ _)
  have h2 : ‖(r • χ) g - χ g‖ ≤ |1 - r| := by
    rw [Pi.smul_apply, ← one_smul ℝ (χ g), smul_smul, mul_one, ← sub_smul, norm_smul,
      Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hχ' g)
  linarith [norm_sub_le_norm_sub_add_norm_sub ⟪v, σ g v⟫_𝕜 ((r • χ) g) (χ g),
    (hψQ g (Set.mem_insert_of_mem 1 hg)).trans_le (min_le_left _ _)]

/-- **Normalized form of weak containment in a family.** A representation is weakly contained in a
family of unitary representations exactly when each coefficient of a unit vector is approximated,
uniformly on compact sets, by convex combinations of coefficients of unit vectors of members of the
family. -/
theorem weaklyContainedInFamily_iff_convexHull (hπ : ∀ i, (π i).IsUnitary) :
    σ.WeaklyContainedInFamily π ↔
      ∀ v : V, ‖v‖ = 1 → ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
        ∃ ψ ∈ convexHull ℝ {ψ : G → 𝕜 | ∃ i, ∃ w : H i, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, π i g w⟫_𝕜) = ψ},
          ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ψ g‖ < ε := by
  refine ⟨fun h v hv Q hQ ε hε ↦ h.exists_mem_convexHull hπ hv hQ hε, fun h ↦
    weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · convert zero_mem (diagonalCoeffSums π).closureOnCompacts using 1
    ext g
    simp
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  -- rescale the approximants for the unit vector `‖v‖⁻¹ • v`
  refine mem_closureOnCompacts_diagonalCoeffSums_iff.2 fun Q hQ ε hε ↦ ?_
  obtain ⟨ψ, hψ, hψQ⟩ := h (((‖v‖⁻¹ : ℝ) : 𝕜) • v)
    (by rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), inv_mul_cancel₀ hv'])
    Q hQ (ε / ‖v‖ ^ 2) (by positivity)
  refine ⟨‖v‖ ^ 2 • ψ, smul_mem_diagonalCoeffSums (convexHull_subset_diagonalCoeffSums hψ)
    (by positivity), fun g hg ↦ ?_⟩
  have h3 := hψQ g hg
  rw [congrFun (inner_ofReal_smul_apply σ ‖v‖⁻¹ v) g, lt_div_iff₀ (by positivity)] at h3
  have h4 : ⟪v, σ g v⟫_𝕜 - (‖v‖ ^ 2 • ψ) g =
      ‖v‖ ^ 2 • ((‖v‖⁻¹ ^ 2 • fun g ↦ ⟪v, σ g v⟫_𝕜) g - ψ g) := by
    rw [Pi.smul_apply, Pi.smul_apply, smul_sub, smul_smul, ← mul_pow, mul_inv_cancel₀ hv',
      one_pow, one_smul]
  rwa [h4, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]

/-- **Normalized form of weak containment.** A representation is weakly contained in a unitary
representation `τ` exactly when each coefficient of a unit vector is approximated, uniformly on
compact sets, by convex combinations of coefficients of unit vectors of `τ`. -/
theorem weaklyContainedIn_iff_convexHull (hτ : τ.IsUnitary) :
    σ.WeaklyContainedIn τ ↔ ∀ v : V, ‖v‖ = 1 → ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ convexHull ℝ {ψ : G → 𝕜 | ∃ w : W, ‖w‖ = 1 ∧ (fun g ↦ ⟪w, τ g w⟫_𝕜) = ψ},
        ∀ g ∈ Q, ‖⟪v, σ g v⟫_𝕜 - ψ g‖ < ε := by
  simpa only [weaklyContainedIn_iff_family, exists_const] using
    weaklyContainedInFamily_iff_convexHull (σ := σ) (π := fun _ : Unit ↦ τ) fun _ ↦ hτ

end Monoid

section Group

/-! ### Testing weak containment on vectors with spanning translates -/

variable [Group G] {σ : ContRepresentation 𝕜 G V} {π : ∀ i, ContRepresentation 𝕜 G (H i)}
  {τ : ContRepresentation 𝕜 G W}

/-- The function `g ↦ ∑ x, ∑ y, conj (a x) * a y * φ (x⁻¹ * g * y)`, which is the coefficient of
`∑ x, a x • σ x v` when `φ` is the coefficient of `v`. -/
private noncomputable def sandwich (a : G →₀ 𝕜) : (G → 𝕜) →+ (G → 𝕜) where
  toFun φ g := positiveDefiniteKernelFinsuppForm (fun x y ↦ φ (x⁻¹ * g * y)) a a
  map_zero' := funext fun _ ↦ positiveDefiniteKernelFinsuppForm_zero_kernel a a
  map_add' _ _ := funext fun _ ↦ positiveDefiniteKernelFinsuppForm_add_kernel _ _ a a

private theorem sandwich_apply (a : G →₀ 𝕜) (φ : G → 𝕜) (g : G) :
    sandwich a φ g = ∑ x ∈ a.support, ∑ y ∈ a.support, conj (a x) * a y * φ (x⁻¹ * g * y) :=
  positiveDefiniteKernelFinsuppForm_def _ a a

private theorem inner_sum_smul_apply (hσ : σ.IsUnitary) (a : G →₀ 𝕜) (v : V) :
    (fun g ↦ ⟪a.sum fun x c ↦ c • σ x v, σ g (a.sum fun x c ↦ c • σ x v)⟫_𝕜) =
      sandwich a fun g ↦ ⟪v, σ g v⟫_𝕜 := by
  ext g
  simp only [sandwich_apply, Finsupp.sum, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_assoc x⁻¹, hσ.inner_map_inv_mul, map_mul, mul_apply_eq_comp]
  ring

private theorem sandwich_mem_diagonalCoeffSums (hπ : ∀ i, (π i).IsUnitary) (a : G →₀ 𝕜)
    {ψ : G → 𝕜} (hψ : ψ ∈ diagonalCoeffSums π) : sandwich a ψ ∈ diagonalCoeffSums π :=
  (diagonalCoeffSums_le_iff (S := (diagonalCoeffSums π).comap (sandwich a))).2 (fun i w ↦ by
    rw [AddSubmonoid.mem_comap, ← inner_sum_smul_apply (hπ i)]
    exact inner_apply_mem_diagonalCoeffSums π i _) hψ

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

private theorem sandwich_mem_closureOnCompacts (hπ : ∀ i, (π i).IsUnitary) (a : G →₀ 𝕜)
    {φ : G → 𝕜} (hφ : φ ∈ (diagonalCoeffSums π).closureOnCompacts) :
    sandwich a φ ∈ (diagonalCoeffSums π).closureOnCompacts := by
  refine mem_closureOnCompacts_diagonalCoeffSums_iff.2 fun Q hQ ε hε ↦ ?_
  set C : ℝ := ∑ x ∈ a.support, ∑ y ∈ a.support, ‖a x‖ * ‖a y‖
  have _ : 0 ≤ C := by positivity
  -- approximate `φ` on the compact union of the sets `x⁻¹ Q y`
  have hK : IsCompact (⋃ x ∈ a.support, ⋃ y ∈ a.support, (fun g ↦ x⁻¹ * g * y) '' Q) :=
    a.support.isCompact_biUnion fun x _ ↦ a.support.isCompact_biUnion fun y _ ↦
      hQ.image ((continuous_mul_const y).comp (continuous_const_mul x⁻¹))
  obtain ⟨ψ, hψ, hψK⟩ := mem_closureOnCompacts_diagonalCoeffSums_iff.1 hφ _ hK (ε / (C + 1))
    (by positivity)
  refine ⟨_, sandwich_mem_diagonalCoeffSums hπ a hψ, fun g hg ↦ ?_⟩
  have hle : ‖sandwich a φ g - sandwich a ψ g‖ ≤ C * (ε / (C + 1)) := by
    rw [← Pi.sub_apply, ← map_sub, sandwich_apply, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun x hx ↦ ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun y hy ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left (hψK _ ?_).le (by positivity)
    exact Set.mem_biUnion hx (Set.mem_biUnion hy ⟨g, hg, rfl⟩)
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

/-- If the coefficient of `v` is approximable, so are those of the vectors in the closed cyclic
subspace of `v`. -/
private theorem inner_apply_mem_closureOnCompacts_of_mem_closure_span (hσ : σ.IsUnitary)
    (hπ : ∀ i, (π i).IsUnitary) {v w : V}
    (hv : (fun g ↦ ⟪v, σ g v⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts)
    (hw : w ∈ (Submodule.span 𝕜 (Set.range fun g ↦ σ g v)).topologicalClosure) :
    (fun g ↦ ⟪w, σ g w⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts := by
  refine closure_minimal (fun u hu ↦ ?_) (isClosed_setOf_inner_apply_mem_closureOnCompacts hσ) hw
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hu
  rw [Set.mem_ofPred_eq, inner_sum_smul_apply hσ]
  exact sandwich_mem_closureOnCompacts hπ a hv

variable [CompleteSpace V]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- The component of a vector `v` orthogonal to a closed invariant subspace has the same coefficient
as some vector of the closed cyclic subspace of `v`. -/
private theorem exists_mem_closure_span_inner_apply_eq (hσ : σ.IsUnitary) {S : Submodule 𝕜 V}
    [S.HasOrthogonalProjection] (hS : ∀ g, ∀ v ∈ S, σ g v ∈ S) (v : V) :
    ∃ u ∈ (Submodule.span 𝕜 (Set.range fun g ↦ σ g v)).topologicalClosure,
      ∀ g, ⟪u, σ g u⟫_𝕜 = ⟪Sᗮ.starProjection v, σ g (Sᗮ.starProjection v)⟫_𝕜 := by
  set C := (Submodule.span 𝕜 (Set.range fun g ↦ σ g v)).topologicalClosure
  have hC (g : G) (w : V) (hw : w ∈ C) : σ g w ∈ C :=
    σ.apply_mem_topologicalClosure_span_range v g hw
  have hvC : v ∈ C := Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨1, by simp⟩
  have : CompleteSpace C := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- the projection to `Sᗮ`, restricted to the closed cyclic subspace `C` of `v`
  let T : ContIntertwiningMap (subrepresentation σ C hC) σ :=
    (hσ.starProjectionIntertwiner fun g _ hw ↦ hσ.apply_mem_orthogonal hS g hw).comp
      (σ.subrepresentationInclusion ⟨C, fun g _ hw ↦ hC g _ hw⟩)
  have hT : T ⟨v, hvC⟩ = Sᗮ.starProjection v := by
    rw [ContIntertwiningMap.comp_apply, IsUnitary.starProjectionIntertwiner_apply,
      subrepresentationInclusion_apply]
  refine ⟨T.toContinuousLinearMap.modulus ⟨v, hvC⟩, Subtype.property _, fun g ↦ ?_⟩
  have h := T.inner_modulus_apply_modulus (hσ.subrepresentation hC) hσ g ⟨v, hvC⟩ ⟨v, hvC⟩
  rwa [Submodule.coe_inner, coe_subrepresentation_apply, hT] at h

/-- The vectors with approximable coefficients are closed under addition. The coefficient of
`v₁ + v₂` involves the cross terms `⟪v₁, σ g v₂⟫`, which need not be approximable a priori. They are
avoided by moving the component of `v₂` in the closed cyclic subspace of `v₁` over to `v₁`. -/
private theorem inner_add_apply_mem_closureOnCompacts (hσ : σ.IsUnitary) (hπ : ∀ i, (π i).IsUnitary)
    {v₁ v₂ : V} (h₁ : (fun g ↦ ⟪v₁, σ g v₁⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts)
    (h₂ : (fun g ↦ ⟪v₂, σ g v₂⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts) :
    (fun g ↦ ⟪v₁ + v₂, σ g (v₁ + v₂)⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts := by
  set C := (Submodule.span 𝕜 (Set.range fun g ↦ σ g v₁)).topologicalClosure
  have hC (g : G) (w : V) (hw : w ∈ C) : σ g w ∈ C :=
    σ.apply_mem_topologicalClosure_span_range v₁ g hw
  have hv₁ : v₁ ∈ C := Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨1, by simp⟩
  have : CompleteSpace C := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- split `v₁ + v₂` along `V = C ⊕ Cᗮ`, where `C` is the closed cyclic subspace of `v₁`
  have ha : v₁ + C.starProjection v₂ ∈ C := add_mem hv₁ (C.starProjection_apply_mem v₂)
  have hsplit : v₁ + v₂ = (v₁ + C.starProjection v₂) + Cᗮ.starProjection v₂ := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hsum : (fun g ↦ ⟪v₁ + v₂, σ g (v₁ + v₂)⟫_𝕜) =
      (fun g ↦ ⟪v₁ + C.starProjection v₂, σ g (v₁ + C.starProjection v₂)⟫_𝕜) +
        fun g ↦ ⟪Cᗮ.starProjection v₂, σ g (Cᗮ.starProjection v₂)⟫_𝕜 := by
    ext g
    rw [hsplit]
    exact hσ.inner_add_map_add_of_mem_orthogonal hC ha (Cᗮ.starProjection_apply_mem v₂) g
  obtain ⟨u, hu, hu'⟩ := exists_mem_closure_span_inner_apply_eq hσ hC v₂
  rw [hsum, ← funext hu']
  exact add_mem (inner_apply_mem_closureOnCompacts_of_mem_closure_span hσ hπ h₁ ha)
    (inner_apply_mem_closureOnCompacts_of_mem_closure_span hσ hπ h₂ hu)

/-- **Weak containment can be tested on vectors with spanning translates.** Let `S` be a set of
vectors of a unitary representation `σ` on a Hilbert space whose translates span a dense subspace.
If the coefficients of the vectors in `S` are approximated, uniformly on compact sets, by finite
sums of coefficients of a family of unitary representations, then `σ` is weakly contained in the
family. -/
theorem weaklyContainedInFamily_of_dense_span (hσ : σ.IsUnitary) (hπ : ∀ i, (π i).IsUnitary)
    {S : Set V} (hS : Dense (Submodule.span 𝕜 (⋃ s ∈ S, Set.range fun g ↦ σ g s) : Set V))
    (h : ∀ s ∈ S, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ ψ ∈ diagonalCoeffSums π, ∀ g ∈ Q, ‖⟪s, σ g s⟫_𝕜 - ψ g‖ < ε) :
    σ.WeaklyContainedInFamily π := by
  refine weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦ closure_minimal (fun u hu ↦ ?_)
    (isClosed_setOf_inner_apply_mem_closureOnCompacts hσ) (hS v)
  -- a translate or a multiple of `u` lies in the closed cyclic subspace of `u`
  have hcyc {u : V} (hu : (fun g ↦ ⟪u, σ g u⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts)
      (c : 𝕜) (x : G) :
      (fun g ↦ ⟪c • σ x u, σ g (c • σ x u)⟫_𝕜) ∈ (diagonalCoeffSums π).closureOnCompacts :=
    inner_apply_mem_closureOnCompacts_of_mem_closure_span hσ hπ hu <|
      Submodule.le_topologicalClosure _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s, hs, x, rfl⟩ := Set.mem_iUnion₂.1 hu
    simpa using hcyc (mem_closureOnCompacts_diagonalCoeffSums_iff.2 (h s hs)) 1 x
  | zero =>
    rw [Set.mem_ofPred_eq]
    convert zero_mem (diagonalCoeffSums π).closureOnCompacts using 1
    ext g
    simp
  | add _ _ _ _ h₁ h₂ => exact inner_add_apply_mem_closureOnCompacts hσ hπ h₁ h₂
  | smul c _ _ h => simpa using hcyc h c 1

/-- Weak containment in a unitary representation can be tested on vectors whose translates span a
dense subspace. -/
theorem weaklyContainedIn_of_dense_span (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) {S : Set V}
    (hS : Dense (Submodule.span 𝕜 (⋃ s ∈ S, Set.range fun g ↦ σ g s) : Set V))
    (h : ∀ s ∈ S, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → W), ∀ g ∈ Q, ‖⟪s, σ g s⟫_𝕜 - ∑ j, ⟪w j, τ g (w j)⟫_𝕜‖ < ε) :
    σ.WeaklyContainedIn τ :=
  weaklyContainedInFamily_of_dense_span hσ (fun _ ↦ hτ) hS fun s hs Q hQ ε hε ↦
    let ⟨n, w, hw⟩ := h s hs Q hQ ε hε
    ⟨_, mem_diagonalCoeffSums_iff.2 ⟨n, fun j ↦ ⟨(), w j⟩, fun _ ↦ rfl⟩, hw⟩

omit [SeparatelyContinuousMul G] in
/-- **Injective intertwining maps give weak containment.** A unitary representation with an
injective bounded intertwining map to a unitary representation `τ`, both on Hilbert spaces, is
weakly contained in `τ`. The map need not be isometric or have closed range. -/
theorem _root_.ContIntertwiningMap.weaklyContainedIn_of_injective [CompleteSpace W]
    {T : ContIntertwiningMap σ τ} (hT : Function.Injective T) (hσ : σ.IsUnitary)
    (hτ : τ.IsUnitary) : σ.WeaklyContainedIn τ := by
  refine weaklyContainedIn_iff_family.2 <|
    weaklyContainedInFamily_iff_mem_closureOnCompacts.2 fun v ↦ ?_
  -- the range of `|T|` is dense, and the coefficient of `|T| u` is the coefficient of `T u`
  have hker : T.toContinuousLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.2 hT
  have hv : v ∈ T.toContinuousLinearMap.modulus.range.topologicalClosure := by
    rw [ContinuousLinearMap.topologicalClosure_range_modulus, hker, Submodule.bot_orthogonal_eq_top]
    trivial
  refine closure_minimal ?_ (isClosed_setOf_inner_apply_mem_closureOnCompacts hσ) hv
  rintro _ ⟨u, rfl⟩
  refine AddSubmonoid.le_closureOnCompacts _ ?_
  rw [ContinuousLinearMap.coe_coe, funext fun g ↦ T.inner_modulus_apply_modulus hσ hτ g u u]
  exact inner_apply_mem_diagonalCoeffSums (fun _ : Unit ↦ τ) () _

omit [SeparatelyContinuousMul G] in
/-- **Nonzero intertwining maps give weak containment.** If there is a nonzero bounded intertwining
map from a topologically irreducible unitary representation `σ` to a unitary representation `τ`,
both on Hilbert spaces, then `σ` is weakly contained in `τ`. -/
theorem IsTopologicallyIrreducible.weaklyContainedIn_of_ne_zero [CompleteSpace W]
    (hirr : σ.IsTopologicallyIrreducible) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    {T : ContIntertwiningMap σ τ} (hT : T ≠ 0) : σ.WeaklyContainedIn τ := by
  refine T.weaklyContainedIn_of_injective ?_ hσ hτ
  rcases (σ.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 _
    T.toContinuousLinearMap.isClosed_ker
      (fun g _ hv ↦ T.toIntertwiningMap.ker.apply_mem_toSubmodule g hv) with h | h
  · exact LinearMap.ker_eq_bot.1 h
  · refine (hT (DFunLike.ext _ _ fun v ↦ ?_)).elim
    have hv : v ∈ T.toContinuousLinearMap.ker := h ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContIntertwiningMap.toContinuousLinearMap_apply] at hv

/-! ### Strong continuity -/

omit [CompleteSpace V] [SeparatelyContinuousMul G] in
/-- A unitary representation of a compactly coherent group with continuous left translations
is strongly continuous if it is weakly contained in a family of strongly continuous
representations. -/
theorem WeaklyContainedInFamily.continuous_apply [ContinuousConstSMul G G]
    [CompactlyCoherentSpace G]
    (h : σ.WeaklyContainedInFamily π) (hσ : σ.IsUnitary)
    (hπ : ∀ i (w : H i), Continuous fun g ↦ π i g w) (v : V) : Continuous fun g ↦ σ g v := by
  have hφ : Continuous fun g ↦ ⟪v, σ g v⟫_𝕜 := continuous_of_mem_closureOnCompacts
    (fun ψ hψ ↦ continuous_of_mem_diagonalCoeffSums hπ hψ)
    (AddSubmonoid.mem_closureOnCompacts.1 (weaklyContainedInFamily_iff_mem_closureOnCompacts.1 h v))
  exact hσ.continuous_apply_of_continuousAt_inner_one hφ.continuousAt

omit [CompleteSpace V] [SeparatelyContinuousMul G] in
/-- A unitary representation of a compactly coherent group with continuous left translations
is strongly continuous if it is weakly contained in a strongly continuous representation. -/
theorem WeaklyContainedIn.continuous_apply [ContinuousConstSMul G G]
    [CompactlyCoherentSpace G] (h : σ.WeaklyContainedIn τ)
    (hσ : σ.IsUnitary) (hτ : ∀ w, Continuous fun g ↦ τ g w) (v : V) :
    Continuous fun g ↦ σ g v :=
  WeaklyContainedInFamily.continuous_apply h hσ (fun _ ↦ hτ) v

end Group

end ContRepresentation
