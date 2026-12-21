/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Absolute reducibility of a matrix representation on a subgroup

Let `ρ : G →* GL(n, k)` be a matrix representation over a field `k` and `H` a subgroup of `G`.
The representation is *absolutely reducible on `H`* (`MonoidHom.IsAbsolutelyReducibleOn ρ H`)
when, after extending scalars to an algebraic closure `k^alg` of `k`, some line of `(k^alg)ⁿ` is
invariant under every `ρ h` with `h ∈ H`; equivalently, the matrices `ρ h` have a common
eigenvector over `k^alg`.

This is how the local hypotheses on a residual two-dimensional Galois representation
`ρ₀ : G_ℚ → GL₂(k)` are phrased: one asks whether `ρ₀` is reducible on a decomposition group `D_Q`
or on an inertia group `I_Q`, the reducibility being tested over `k^alg`
(Calegari–Geraghty, §3.1 and Definition 3.1). A prime `ℓ ≡ -1 mod p` with `ρ₀` absolutely
irreducible on `D_Q` but absolutely reducible on `I_Q` is *vexing*, and at a ramified prime where
`ρ₀` is absolutely reducible on `D_Q` the inertia invariants of `ρ₀` are required to be nonzero.

The predicate is unchanged when the representation is conjugated by an invertible matrix, and when
the subgroup is conjugated by an element of `G`; in particular it does not depend on the choice of
a prime `Q` above `ℓ` in a Galois orbit, for decomposition groups (stabilizers) and inertia groups
alike. When `n` is nonempty it holds on the trivial subgroup, and more generally on every
subgroup whose image consists of commuting matrices; it passes to smaller subgroups. Two elements
`g, h ∈ H` with `ρ(h g h⁻¹) = ρ(g)⁻¹` and `ρ(g)² - 1` invertible exclude it: a common eigenvector
would be an eigenvector of `ρ(g)` with eigenvalue `±1`. This covers the standard two-dimensional
representation of `S₃` in characteristic other than `3`, where a `3`-cycle has two eigenlines
and a transposition exchanges them.

In dimension two an invariant line is the same as a proper nonzero subrepresentation, so
absolute reducibility on `H` is the failure of absolute irreducibility of the restriction to `H`.
Hence it may be tested over any algebraically closed extension of `k`, not only the chosen
algebraic closure, and it is unchanged by extending the coefficient field. On `H = ⊤` it is the
failure of absolute irreducibility of `ρ`. In every dimension at least two, absolute reducibility
on `H` rules out absolute irreducibility of the restriction to `H`.

## Main definitions

* `MonoidHom.IsAbsolutelyReducibleOn ρ H`: the extension of scalars of the restriction of `ρ` to
  `H` to `AlgebraicClosure k` has an invariant line.

## Main results

* `MonoidHom.isAbsolutelyReducibleOn_iff`: the matrices `ρ h`, `h ∈ H`, have a common
  eigenvector over the algebraic closure.
* `MonoidHom.IsAbsolutelyReducibleOn.mono`: absolute reducibility passes to smaller subgroups.
* `MonoidHom.isAbsolutelyReducibleOn_conj_iff`: invariance under conjugating `ρ` by a matrix.
* `MonoidHom.isAbsolutelyReducibleOn_comp_iff`: the restriction along a homomorphism `f` to a
  subgroup `H'` is the restriction of `ρ` to `f(H')`.
* `MonoidHom.isAbsolutelyReducibleOn_map_conj_iff`,
  `MonoidHom.isAbsolutelyReducibleOn_stabilizer_smul_iff`,
  `MonoidHom.isAbsolutelyReducibleOn_inertia_smul_iff`: invariance under conjugating the
  subgroup, in particular for the decomposition and inertia groups of `σ • Q` and `Q`.
* `MonoidHom.isAbsolutelyReducibleOn_of_commute`, `MonoidHom.isAbsolutelyReducibleOn_bot`,
  `MonoidHom.isAbsolutelyReducibleOn_zpowers`: commuting matrices are absolutely reducible.
* `MonoidHom.not_isAbsolutelyReducibleOn_of_apply_mul_mul_inv_eq_inv`: the dihedral obstruction.
* `MonoidHom.IsAbsolutelyReducibleOn.not_isAbsolutelyIrreducible`: absolute reducibility excludes
  absolute irreducibility of the restriction in dimension at least two.
* `MonoidHom.isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible`,
  `MonoidHom.isAbsolutelyReducibleOn_iff_hasInvariantLine_map`,
  `MonoidHom.isAbsolutelyReducibleOn_map_iff`, `MonoidHom.isAbsolutelyReducibleOn_top_iff`: in
  dimension two, the comparison with absolute irreducibility, independence of the algebraically
  closed field, invariance under extension of the coefficient field, and the case `H = ⊤`.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3.1 and Definition 3.1.
-/

public section

open Matrix Module

open scoped Pointwise

namespace MonoidHom

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- A matrix representation `ρ : G →* GL(n, k)` over a field is **absolutely reducible on** a
subgroup `H` of `G` if, after extension of scalars to the algebraic closure of `k`, some line is
invariant under every `ρ h` with `h ∈ H`. -/
def IsAbsolutelyReducibleOn (ρ : G →* GL n k) (H : Subgroup G) : Prop :=
  ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
    (ρ.comp H.subtype)).HasInvariantLine

variable {ρ : G →* GL n k} {H K : Subgroup G}

/-- **Absolute reducibility is a common eigenvector over the algebraic closure.** `ρ` is absolutely
reducible on `H` exactly when the matrices `ρ h`, `h ∈ H`, with entries mapped to the algebraic
closure of `k`, have a common eigenvector there. -/
theorem isAbsolutelyReducibleOn_iff :
    ρ.IsAbsolutelyReducibleOn H ↔ ∃ v : n → AlgebraicClosure k, v ≠ 0 ∧
      ∀ g ∈ H, ∃ c : AlgebraicClosure k,
        (ρ g : Matrix n n k).map (algebraMap k (AlgebraicClosure k)) *ᵥ v = c • v := by
  simp [IsAbsolutelyReducibleOn, hasInvariantLine_iff_exists_mulVec_eq_smul]

/-- An invariant line over `k` of the restriction of `ρ` to `H` makes `ρ` absolutely reducible
on `H`. -/
theorem HasInvariantLine.isAbsolutelyReducibleOn (h : (ρ.comp H.subtype).HasInvariantLine) :
    ρ.IsAbsolutelyReducibleOn H :=
  h.map _

/-- **Absolute reducibility passes to smaller subgroups.** A line invariant under every `ρ h` with
`h ∈ K` is invariant under those with `h` in a smaller subgroup `H`. -/
theorem IsAbsolutelyReducibleOn.mono (h : ρ.IsAbsolutelyReducibleOn K) (hHK : H ≤ K) :
    ρ.IsAbsolutelyReducibleOn H := by
  obtain ⟨v, hv, hρ⟩ := isAbsolutelyReducibleOn_iff.1 h
  exact isAbsolutelyReducibleOn_iff.2 ⟨v, hv, fun g hg ↦ hρ g (hHK hg)⟩

/-- Absolute reducibility is antitone in the subgroup. -/
theorem antitone_isAbsolutelyReducibleOn : Antitone ρ.IsAbsolutelyReducibleOn :=
  fun _ _ hHK h ↦ h.mono hHK

/-- **Conjugation by a matrix.** Conjugating `ρ` by an invertible matrix `P` does not change
absolute reducibility on any subgroup. -/
@[simp]
theorem isAbsolutelyReducibleOn_conj_iff (P : GL n k) :
    ((MulAut.conj P : GL n k →* GL n k).comp ρ).IsAbsolutelyReducibleOn H ↔
      ρ.IsAbsolutelyReducibleOn H := by
  have hcomp : (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
      (((MulAut.conj P : GL n k →* GL n k).comp ρ).comp H.subtype) =
      (MulAut.conj (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)) P) :
          GL n (AlgebraicClosure k) →* GL n (AlgebraicClosure k)).comp
        ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp (ρ.comp H.subtype)) := by
    ext g : 1
    simp
  rw [IsAbsolutelyReducibleOn, hcomp, hasInvariantLine_conj_iff, IsAbsolutelyReducibleOn]

/-- **Restriction along a homomorphism.** For `f : G' →* G` and a subgroup `H'` of `G'`, the
representation `ρ ∘ f` is absolutely reducible on `H'` exactly when `ρ` is absolutely reducible on
the image `f(H')`: both ask for a common eigenvector of the same matrices. -/
theorem isAbsolutelyReducibleOn_comp_iff {G' : Type*} [Group G'] (f : G' →* G)
    (H' : Subgroup G') :
    (ρ.comp f).IsAbsolutelyReducibleOn H' ↔ ρ.IsAbsolutelyReducibleOn (H'.map f) := by
  simp only [isAbsolutelyReducibleOn_iff, Subgroup.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, comp_apply]

/-- **Conjugation of the subgroup.** Absolute reducibility on the conjugate subgroup `g H g⁻¹`
is absolute reducibility on `H`: the matrix `ρ g` carries an invariant line of `H` to one of
`g H g⁻¹`. -/
@[simp]
theorem isAbsolutelyReducibleOn_map_conj_iff (g : G) :
    ρ.IsAbsolutelyReducibleOn (H.map (MulAut.conj g : G →* G)) ↔ ρ.IsAbsolutelyReducibleOn H := by
  have hcomp : ρ.comp (MulAut.conj g : G →* G) = (MulAut.conj (ρ g) : GL n k →* GL n k).comp ρ := by
    ext h : 1
    simp
  rw [← isAbsolutelyReducibleOn_comp_iff, hcomp, isAbsolutelyReducibleOn_conj_iff]

/-- **Decomposition groups of conjugate primes.** For an action of `G` on `α`, absolute
reducibility on the stabilizer of `σ • a` is absolute reducibility on the stabilizer of `a`. For
the decomposition groups of primes in one Galois orbit, it does not depend on the prime. -/
theorem isAbsolutelyReducibleOn_stabilizer_smul_iff {α : Type*} [MulAction G α] (σ : G) (a : α) :
    ρ.IsAbsolutelyReducibleOn (MulAction.stabilizer G (σ • a)) ↔
      ρ.IsAbsolutelyReducibleOn (MulAction.stabilizer G a) := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    isAbsolutelyReducibleOn_map_conj_iff]

/-- **Inertia groups of conjugate primes.** For an action of `G` on a ring `R` and an ideal `Q`,
absolute reducibility on the inertia group of `σ • Q` is absolute reducibility on that of `Q`. -/
theorem isAbsolutelyReducibleOn_inertia_smul_iff {R : Type*} [Ring R] [MulSemiringAction G R]
    (σ : G) (Q : Ideal R) :
    ρ.IsAbsolutelyReducibleOn ((σ • Q).inertia G) ↔ ρ.IsAbsolutelyReducibleOn (Q.inertia G) := by
  rw [Ideal.inertia_smul, isAbsolutelyReducibleOn_map_conj_iff]

/-- **Commuting matrices are absolutely reducible.** If the matrices `ρ h`, `h ∈ H`, commute
pairwise, then over the algebraic closure they have a common eigenvector, so `ρ` is absolutely
reducible on `H` (as soon as `n` is nonempty). -/
theorem isAbsolutelyReducibleOn_of_commute [Nonempty n]
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, Commute (ρ g : Matrix n n k) (ρ h)) :
    ρ.IsAbsolutelyReducibleOn H := by
  let σ := Representation.ofGL
    ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp (ρ.comp H.subtype))
  have hσ : Pairwise fun g h ↦ Commute (σ g) (σ h) := fun g h _ ↦ by
    simp only [σ, Representation.ofGL_apply]
    exact ((hcomm g g.property h h.property).map
      (algebraMap k (AlgebraicClosure k)).mapMatrix).map Matrix.toLinAlgEquiv'
  obtain ⟨χ, v, hv, hχ⟩ :=
    TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed σ hσ
  refine hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨v, hv, fun g ↦ ⟨χ g, ?_⟩⟩
  simpa [σ, Representation.ofGL_apply] using hχ g

/-- The trivial subgroup: every line is invariant under the identity. -/
@[simp]
theorem isAbsolutelyReducibleOn_bot [Nonempty n] : ρ.IsAbsolutelyReducibleOn ⊥ :=
  isAbsolutelyReducibleOn_of_commute fun g hg h _ ↦ by
    simp [Subgroup.mem_bot.1 hg]

/-- A cyclic subgroup: the powers of one matrix have a common eigenvector over the algebraic
closure. -/
theorem isAbsolutelyReducibleOn_zpowers [Nonempty n] (g : G) :
    ρ.IsAbsolutelyReducibleOn (Subgroup.zpowers g) :=
  isAbsolutelyReducibleOn_of_commute fun _ hx _ hy ↦ by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact (((Commute.refl g).zpow_zpow i j).map ρ).units_val

/-- **The dihedral obstruction.** If `H` contains elements `g` and `h` with
`ρ(h g h⁻¹) = ρ(g)⁻¹` and `ρ(g)² - 1` invertible, then `ρ` is not absolutely reducible on `H`:
this is `MonoidHom.not_hasInvariantLine_of_apply_mul_mul_inv_eq_inv` over the algebraic
closure. -/
theorem not_isAbsolutelyReducibleOn_of_apply_mul_mul_inv_eq_inv {g h : G} (hg : g ∈ H)
    (hh : h ∈ H) (hgh : ρ (h * g * h⁻¹) = (ρ g)⁻¹)
    (hdet : ((ρ g : Matrix n n k) ^ 2 - 1).det ≠ 0) :
    ¬ ρ.IsAbsolutelyReducibleOn H := by
  refine not_hasInvariantLine_of_apply_mul_mul_inv_eq_inv (g := ⟨g, hg⟩) (h := ⟨h, hh⟩)
    (by simp [hgh]) ?_
  have hmap := (FaithfulSMul.algebraMap_eq_zero_iff k (AlgebraicClosure k)).not.2 hdet
  rwa [RingHom.map_det, map_sub, map_pow, map_one] at hmap

/-- **Absolute reducibility excludes absolute irreducibility.** In dimension at least two, if `ρ`
is absolutely reducible on `H`, then its restriction to `H` is not absolutely irreducible. -/
theorem IsAbsolutelyReducibleOn.not_isAbsolutelyIrreducible (h : ρ.IsAbsolutelyReducibleOn H)
    (hn : 1 < Fintype.card n) :
    ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible := by
  rw [← Representation.isAbsolutelyIrreducible_ofGL_map_iff (K := AlgebraicClosure k)]
  exact HasInvariantLine.not_isAbsolutelyIrreducible_ofGL h hn

section FinTwo

/-- **Absolute reducibility in dimension two.** A two-dimensional `ρ` is absolutely reducible on
`H` exactly when its restriction to `H` is not absolutely irreducible. -/
theorem isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible (hn : Fintype.card n = 2) :
    ρ.IsAbsolutelyReducibleOn H ↔
      ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible :=
  hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn

/-- **Any algebraically closed field tests absolute reducibility.** In dimension two, `ρ` is
absolutely reducible on `H` exactly when the restriction of `ρ` to `H` has an invariant line after
extension of scalars to any algebraically closed extension `K` of `k`. -/
theorem isAbsolutelyReducibleOn_iff_hasInvariantLine_map (hn : Fintype.card n = 2)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K] :
    ρ.IsAbsolutelyReducibleOn H ↔
      ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype)).HasInvariantLine := by
  rw [isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible hn,
    hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn]

/-- **Extension of the coefficient field.** In dimension two, extending the scalars of `ρ` to a
field extension `K` of `k` does not change absolute reducibility on any subgroup. -/
@[simp]
theorem isAbsolutelyReducibleOn_map_iff (hn : Fintype.card n = 2) {K : Type*} [Field K]
    [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp ρ).IsAbsolutelyReducibleOn H ↔
      ρ.IsAbsolutelyReducibleOn H := by
  rw [isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible hn,
    isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible hn, comp_assoc,
    Representation.isAbsolutelyIrreducible_ofGL_map_iff]

/-- **Absolute reducibility on the whole group.** In dimension two, `ρ` is absolutely reducible on
`⊤` exactly when it is not absolutely irreducible. -/
theorem isAbsolutelyReducibleOn_top_iff (hn : Fintype.card n = 2) :
    ρ.IsAbsolutelyReducibleOn ⊤ ↔ ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  rw [isAbsolutelyReducibleOn_iff_not_isAbsolutelyIrreducible hn, Representation.ofGL_comp,
    isAbsolutelyIrreducible_comp_surjective_iff _ fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩]

end FinTwo

end MonoidHom
