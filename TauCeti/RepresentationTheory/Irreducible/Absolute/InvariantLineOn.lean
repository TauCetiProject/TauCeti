/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.RepresentationTheory.Irreducible.Absolute.Restriction
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Invariant lines over the algebraic closure on a subgroup

Let `ρ : G →* GL(n, k)` be a matrix representation over a field `k` and `H` a subgroup of `G`.
The predicate `MonoidHom.HasAbsoluteInvariantLineOn ρ H` holds when, after extending scalars to an
algebraic closure `k^alg` of `k`, some line of `(k^alg)ⁿ` is invariant under every `ρ h` with
`h ∈ H`; equivalently, the matrices `ρ h` have a common eigenvector over `k^alg`.

In dimension two an invariant line is the same as a proper nonzero subrepresentation, so there
this predicate is *absolute reducibility on `H`*. In other dimensions the two notions differ: in
dimension one every representation has an invariant line but is irreducible, and from dimension
three on a representation can be reducible without any invariant line (for instance when its only
proper nonzero invariant subspace is an absolutely irreducible plane). Only the implication from
an invariant line to the failure of absolute irreducibility holds in every dimension at least two.

In dimension two this is how the local hypotheses on a residual two-dimensional Galois
representation `ρ₀ : G_ℚ → GL₂(k)` are phrased: one asks whether `ρ₀` is reducible on a
decomposition group `D_Q` or on an inertia group `I_Q`, the reducibility being tested over `k^alg`
(Calegari–Geraghty, §3.1 and Definition 3.1). A prime `ℓ ≡ -1 mod p` with `ρ₀` absolutely
irreducible on `D_Q` but absolutely reducible on `I_Q` is *vexing*, and at a ramified prime where
`ρ₀` is absolutely reducible on `D_Q` the inertia invariants of `ρ₀` are required to be nonzero.
Each of these reducibility conditions is `HasAbsoluteInvariantLineOn` for a two-dimensional `ρ₀`.

The predicate is unchanged when the representation is conjugated by an invertible matrix or
twisted by a character, and when the subgroup is conjugated by an element of `G`; in particular it does not depend on the choice of
a prime `Q` above `ℓ` in a Galois orbit, for decomposition groups (stabilizers) and inertia groups
alike. When `n` is nonempty it holds on every subgroup acting trivially (such as the trivial
subgroup, or an inertia group at an unramified prime), and more generally on every
subgroup whose image consists of commuting matrices; it passes to smaller subgroups. Two elements
`g, h ∈ H` with `ρ(h g h⁻¹) = ρ(g)⁻¹` and `ρ(g)² - 1` invertible exclude it: a common eigenvector
would be an eigenvector of `ρ(g)` with eigenvalue `±1`. This covers the standard two-dimensional
representation of `S₃` in characteristic other than `3`, where a `3`-cycle has two eigenlines
and a transposition exchanges them. Away from characteristic `2`, two anticommuting values on `H`
exclude it as well.

In every dimension, an invariant line over `k^alg` on `H` gives one over every algebraically closed
extension of `k`, so the predicate survives every extension of the coefficient field.

In dimension two the predicate is the failure of absolute irreducibility of the restriction to
`H`. Hence it may be tested over any algebraically closed extension of `k`, not only the chosen
algebraic closure, and it is unchanged by extending the coefficient field. On `H = ⊤` it is the
failure of absolute irreducibility of `ρ`. In every dimension at least two, an invariant line over
`k^alg` on `H` rules out absolute irreducibility of the restriction to `H`.

## Main definitions

* `MonoidHom.HasAbsoluteInvariantLineOn ρ H`: the extension of scalars of the restriction of `ρ` to
  `H` to `AlgebraicClosure k` has an invariant line.

## Main results

* `MonoidHom.hasAbsoluteInvariantLineOn_iff`: the matrices `ρ h`, `h ∈ H`, have a common
  eigenvector over the algebraic closure.
* `MonoidHom.HasAbsoluteInvariantLineOn.mono`: the predicate passes to smaller subgroups.
* `MonoidHom.hasAbsoluteInvariantLineOn_conj_iff`: invariance under conjugating `ρ` by a matrix.
* `MonoidHom.hasAbsoluteInvariantLineOn_scalarTwist_iff`: invariance under twisting `ρ` by a
  character.
* `MonoidHom.hasAbsoluteInvariantLineOn_comp_iff`: the restriction along a homomorphism `f` to a
  subgroup `H'` is the restriction of `ρ` to `f(H')`.
* `MonoidHom.hasAbsoluteInvariantLineOn_map_conj_iff`,
  `MonoidHom.hasAbsoluteInvariantLineOn_stabilizer_smul_iff`,
  `MonoidHom.hasAbsoluteInvariantLineOn_inertia_smul_iff`: invariance under conjugating the
  subgroup, in particular for the decomposition and inertia groups of `σ • Q` and `Q`.
* `MonoidHom.hasAbsoluteInvariantLineOn_of_commute`, `MonoidHom.hasAbsoluteInvariantLineOn_bot`,
  `MonoidHom.hasAbsoluteInvariantLineOn_zpowers`: commuting matrices have a common eigenvector.
* `MonoidHom.hasAbsoluteInvariantLineOn_of_le_ker`: a trivially acting subgroup.
* `MonoidHom.not_hasAbsoluteInvariantLineOn_of_mul_eq_inv_mul`: the dihedral obstruction.
* `MonoidHom.not_hasAbsoluteInvariantLineOn_of_mul_eq_neg_mul`: anticommuting values exclude an
  absolute invariant line away from characteristic `2`.
* `MonoidHom.HasAbsoluteInvariantLineOn.hasInvariantLine_map`,
  `MonoidHom.HasAbsoluteInvariantLineOn.map`: in every dimension, an absolute invariant line gives
  an invariant line over every algebraically closed extension of `k`, and survives extension of
  the coefficient field.
* `MonoidHom.HasAbsoluteInvariantLineOn.not_isAbsolutelyIrreducible`: an invariant line excludes
  absolute irreducibility of the restriction in dimension at least two.
* `MonoidHom.hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible`,
  `MonoidHom.hasAbsoluteInvariantLineOn_iff_hasInvariantLine_map`,
  `MonoidHom.hasAbsoluteInvariantLineOn_map_iff`, `MonoidHom.hasAbsoluteInvariantLineOn_top_iff`: in
  dimension two, the identification with absolute reducibility, independence of the algebraically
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

/-- A matrix representation `ρ : G →* GL(n, k)` over a field **has an absolute invariant line on**
a subgroup `H` of `G` if, after extension of scalars to the algebraic closure of `k`, some line is
invariant under every `ρ h` with `h ∈ H`. In dimension two this is absolute reducibility on `H`
(`MonoidHom.hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible`); in other dimensions it is
not. -/
def HasAbsoluteInvariantLineOn (ρ : G →* GL n k) (H : Subgroup G) : Prop :=
  ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
    (ρ.comp H.subtype)).HasInvariantLine

variable {ρ : G →* GL n k} {H K : Subgroup G}

/-- **A common eigenvector over the algebraic closure.** `ρ` has an absolute invariant line on `H`
exactly when the matrices `ρ h`, `h ∈ H`, with entries mapped to the algebraic
closure of `k`, have a common eigenvector there. -/
theorem hasAbsoluteInvariantLineOn_iff :
    ρ.HasAbsoluteInvariantLineOn H ↔ ∃ v : n → AlgebraicClosure k, v ≠ 0 ∧
      ∀ g ∈ H, ∃ c : AlgebraicClosure k,
        (ρ g : Matrix n n k).map (algebraMap k (AlgebraicClosure k)) *ᵥ v = c • v := by
  simp [HasAbsoluteInvariantLineOn, hasInvariantLine_iff_exists_mulVec_eq_smul]

/-- An invariant line over `k` of the restriction of `ρ` to `H` gives `ρ` an absolute invariant
line on `H`. -/
theorem HasInvariantLine.hasAbsoluteInvariantLineOn (h : (ρ.comp H.subtype).HasInvariantLine) :
    ρ.HasAbsoluteInvariantLineOn H :=
  h.map _

/-- **Passing to smaller subgroups.** A line invariant under every `ρ h` with
`h ∈ K` is invariant under those with `h` in a smaller subgroup `H`. -/
theorem HasAbsoluteInvariantLineOn.mono (h : ρ.HasAbsoluteInvariantLineOn K) (hHK : H ≤ K) :
    ρ.HasAbsoluteInvariantLineOn H := by
  obtain ⟨v, hv, hρ⟩ := hasAbsoluteInvariantLineOn_iff.1 h
  exact hasAbsoluteInvariantLineOn_iff.2 ⟨v, hv, fun g hg ↦ hρ g (hHK hg)⟩

/-- Having an absolute invariant line is antitone in the subgroup. -/
theorem antitone_hasAbsoluteInvariantLineOn : Antitone ρ.HasAbsoluteInvariantLineOn :=
  fun _ _ hHK h ↦ h.mono hHK

/-- **Conjugation by a matrix.** Conjugating `ρ` by an invertible matrix `P` does not change
whether it has an absolute invariant line on a subgroup. -/
@[simp]
theorem hasAbsoluteInvariantLineOn_conj_iff (P : GL n k) :
    ((MulAut.conj P : GL n k →* GL n k).comp ρ).HasAbsoluteInvariantLineOn H ↔
      ρ.HasAbsoluteInvariantLineOn H := by
  have hcomp : (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
      (((MulAut.conj P : GL n k →* GL n k).comp ρ).comp H.subtype) =
      (MulAut.conj (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)) P) :
          GL n (AlgebraicClosure k) →* GL n (AlgebraicClosure k)).comp
        ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp (ρ.comp H.subtype)) := by
    ext g : 1
    simp
  rw [HasAbsoluteInvariantLineOn, hcomp, hasInvariantLine_conj_iff, HasAbsoluteInvariantLineOn]

/-- **Twisting by a character.** Twisting `ρ` by a character `η : G →* kˣ` does not change whether
it has an absolute invariant line on a subgroup: each `η g • ρ g` has the same eigenvectors as
`ρ g`. -/
@[simp]
theorem hasAbsoluteInvariantLineOn_scalarTwist_iff (η : G →* kˣ) :
    (η.scalarTwist ρ).HasAbsoluteInvariantLineOn H ↔ ρ.HasAbsoluteInvariantLineOn H := by
  rw [HasAbsoluteInvariantLineOn, scalarTwist_comp, map_comp_scalarTwist,
    hasInvariantLine_scalarTwist_iff, HasAbsoluteInvariantLineOn]

/-- **Restriction along a homomorphism.** For `f : G' →* G` and a subgroup `H'` of `G'`, the
representation `ρ ∘ f` has an absolute invariant line on `H'` exactly when `ρ` has one on the
image `f(H')`: both ask for a common eigenvector of the same matrices. -/
theorem hasAbsoluteInvariantLineOn_comp_iff {G' : Type*} [Group G'] (f : G' →* G)
    (H' : Subgroup G') :
    (ρ.comp f).HasAbsoluteInvariantLineOn H' ↔ ρ.HasAbsoluteInvariantLineOn (H'.map f) := by
  simp only [hasAbsoluteInvariantLineOn_iff, Subgroup.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, comp_apply]

/-- **Conjugation of the subgroup.** `ρ` has an absolute invariant line on the conjugate subgroup
`g H g⁻¹` exactly when it has one on `H`: the matrix `ρ g` carries an invariant line of `H` to one
of `g H g⁻¹`. -/
@[simp]
theorem hasAbsoluteInvariantLineOn_map_conj_iff (g : G) :
    ρ.HasAbsoluteInvariantLineOn (H.map (MulAut.conj g : G →* G)) ↔
      ρ.HasAbsoluteInvariantLineOn H := by
  have hcomp : ρ.comp (MulAut.conj g : G →* G) = (MulAut.conj (ρ g) : GL n k →* GL n k).comp ρ := by
    ext h : 1
    simp
  rw [← hasAbsoluteInvariantLineOn_comp_iff, hcomp, hasAbsoluteInvariantLineOn_conj_iff]

/-- **Decomposition groups of conjugate primes.** For an action of `G` on `α`, `ρ` has an
absolute invariant line on the stabilizer of `σ • a` exactly when it has one on the stabilizer of
`a`. For the decomposition groups of primes in one Galois orbit, it does not depend on the prime. -/
theorem hasAbsoluteInvariantLineOn_stabilizer_smul_iff {α : Type*} [MulAction G α] (σ : G)
    (a : α) :
    ρ.HasAbsoluteInvariantLineOn (MulAction.stabilizer G (σ • a)) ↔
      ρ.HasAbsoluteInvariantLineOn (MulAction.stabilizer G a) := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    hasAbsoluteInvariantLineOn_map_conj_iff]

/-- **Inertia groups of conjugate primes.** For an action of `G` on a ring `R` and an ideal `Q`,
`ρ` has an absolute invariant line on the inertia group of `σ • Q` exactly when it has one on
that of `Q`. -/
theorem hasAbsoluteInvariantLineOn_inertia_smul_iff {R : Type*} [Ring R] [MulSemiringAction G R]
    (σ : G) (Q : Ideal R) :
    ρ.HasAbsoluteInvariantLineOn ((σ • Q).inertia G) ↔
      ρ.HasAbsoluteInvariantLineOn (Q.inertia G) := by
  rw [Ideal.inertia_smul, hasAbsoluteInvariantLineOn_map_conj_iff]

/-- **Commuting matrices have a common eigenvector.** If the matrices `ρ h`, `h ∈ H`, commute
pairwise, then over the algebraic closure they have a common eigenvector, so `ρ` has an absolute
invariant line on `H` (as soon as `n` is nonempty). -/
theorem hasAbsoluteInvariantLineOn_of_commute [Nonempty n]
    (hcomm : ∀ g ∈ H, ∀ h ∈ H, Commute (ρ g : Matrix n n k) (ρ h)) :
    ρ.HasAbsoluteInvariantLineOn H := by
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
theorem hasAbsoluteInvariantLineOn_bot [Nonempty n] : ρ.HasAbsoluteInvariantLineOn ⊥ :=
  hasAbsoluteInvariantLineOn_of_commute fun g hg h _ ↦ by
    simp [Subgroup.mem_bot.1 hg]

/-- **A trivially acting subgroup.** If `H` lies in the kernel of `ρ`, every line is invariant
under `ρ h` for `h ∈ H`, so `ρ` has an absolute invariant line on `H` (as soon as `n` is
nonempty). -/
theorem hasAbsoluteInvariantLineOn_of_le_ker [Nonempty n] (hH : H ≤ ρ.ker) :
    ρ.HasAbsoluteInvariantLineOn H :=
  hasAbsoluteInvariantLineOn_of_commute fun g hg h hh ↦ by
    simp [mem_ker.1 (hH hg), mem_ker.1 (hH hh)]

/-- A cyclic subgroup: the powers of one matrix have a common eigenvector over the algebraic
closure. -/
theorem hasAbsoluteInvariantLineOn_zpowers [Nonempty n] (g : G) :
    ρ.HasAbsoluteInvariantLineOn (Subgroup.zpowers g) :=
  hasAbsoluteInvariantLineOn_of_commute fun _ hx _ hy ↦ by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact (((Commute.refl g).zpow_zpow i j).map ρ).units_val

/-- **The dihedral obstruction.** If `H` contains elements `g` and `h` with
`ρ(h) ρ(g) = ρ(g)⁻¹ ρ(h)` and `ρ(g)² - 1` invertible, then `ρ` has no absolute invariant line on
`H`: this is `MonoidHom.not_hasInvariantLine_of_mul_eq_inv_mul` over the algebraic closure. -/
theorem not_hasAbsoluteInvariantLineOn_of_mul_eq_inv_mul {g h : G} (hg : g ∈ H) (hh : h ∈ H)
    (hgh : ρ h * ρ g = (ρ g)⁻¹ * ρ h) (hdet : ((ρ g : Matrix n n k) ^ 2 - 1).det ≠ 0) :
    ¬ ρ.HasAbsoluteInvariantLineOn H := by
  refine not_hasInvariantLine_of_mul_eq_inv_mul (g := ⟨g, hg⟩) (h := ⟨h, hh⟩) ?_ ?_
  · simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← map_mul, hgh, map_mul, map_inv]
  · have hmap := (FaithfulSMul.algebraMap_eq_zero_iff k (AlgebraicClosure k)).not.2 hdet
    rwa [RingHom.map_det, map_sub, map_pow, map_one] at hmap

/-- **The anticommuting obstruction.** If `H` contains elements `g` and `h` whose values
anticommute, `ρ g * ρ h = -(ρ h * ρ g)`, and `2 ≠ 0` in `k`, then `ρ` has no absolute invariant
line on `H`: this is `MonoidHom.not_hasInvariantLine_of_mul_eq_neg_mul` over the algebraic
closure. -/
theorem not_hasAbsoluteInvariantLineOn_of_mul_eq_neg_mul (h2 : (2 : k) ≠ 0) {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) (hgh : (ρ g : Matrix n n k) * ρ h = -((ρ h : Matrix n n k) * ρ g)) :
    ¬ ρ.HasAbsoluteInvariantLineOn H := by
  refine not_hasInvariantLine_of_mul_eq_neg_mul (g := ⟨g, hg⟩) (h := ⟨h, hh⟩) ?_ ?_
  · rwa [← map_ofNat (algebraMap k (AlgebraicClosure k)), ne_eq,
      FaithfulSMul.algebraMap_eq_zero_iff]
  · simp only [comp_apply, Subgroup.subtype_apply, GeneralLinearGroup.val_map_apply,
      ← RingHom.mapMatrix_apply, ← map_mul, hgh, map_neg]

/-- **Any algebraically closed extension.** If `ρ` has an absolute invariant line on `H`, then for
every algebraically closed field `K` with `[Algebra k K]` the extension of scalars of `ρ` to `K`,
restricted to `H`, has an invariant line: embed `AlgebraicClosure k` into `K` over `k` and carry
the invariant line along the embedding. In dimension two the converse holds
(`MonoidHom.hasAbsoluteInvariantLineOn_iff_hasInvariantLine_map`). -/
theorem HasAbsoluteInvariantLineOn.hasInvariantLine_map (h : ρ.HasAbsoluteInvariantLineOn H)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype)).HasInvariantLine := by
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have hρ : (GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype) =
      (GeneralLinearGroup.map (φ : AlgebraicClosure k →+* K)).comp
        ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp (ρ.comp H.subtype)) := by
    ext g i j
    simp
  rw [hρ]
  exact HasInvariantLine.map h _

/-- **Extension of the coefficient field preserves an absolute invariant line.** In every
dimension, if `ρ` has an absolute invariant line on `H`, then so does its extension of scalars
along any homomorphism of fields `f : k →+* K`. In dimension two the converse holds
(`MonoidHom.hasAbsoluteInvariantLineOn_map_iff`). -/
theorem HasAbsoluteInvariantLineOn.map (h : ρ.HasAbsoluteInvariantLineOn H) {K : Type*} [Field K]
    (f : k →+* K) : ((GeneralLinearGroup.map f).comp ρ).HasAbsoluteInvariantLineOn H := by
  -- View `AlgebraicClosure K` as an algebraically closed extension of `k` through `f`.
  let : Algebra k (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp f).toAlgebra
  have hρ : (GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K))).comp
      (((GeneralLinearGroup.map f).comp ρ).comp H.subtype) =
      (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure K))).comp (ρ.comp H.subtype) := by
    ext g i j
    simp [RingHom.algebraMap_toAlgebra]
  rw [HasAbsoluteInvariantLineOn, hρ]
  exact h.hasInvariantLine_map

/-- **An invariant line excludes absolute irreducibility.** In dimension at least two, if `ρ` has
an absolute invariant line on `H`, then its restriction to `H` is not absolutely irreducible. The
converse fails from dimension three on. -/
theorem HasAbsoluteInvariantLineOn.not_isAbsolutelyIrreducible
    (h : ρ.HasAbsoluteInvariantLineOn H) (hn : 1 < Fintype.card n) :
    ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible := by
  rw [← Representation.isAbsolutelyIrreducible_ofGL_map_iff (K := AlgebraicClosure k)]
  exact HasInvariantLine.not_isAbsolutelyIrreducible_ofGL h hn

section FinTwo

/-- **Absolute reducibility in dimension two.** A two-dimensional `ρ` has an absolute invariant
line on `H`, that is, it is absolutely reducible on `H`, exactly when its restriction to `H` is
not absolutely irreducible. -/
theorem hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible (hn : Fintype.card n = 2) :
    ρ.HasAbsoluteInvariantLineOn H ↔
      ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible :=
  hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn

/-- **Any algebraically closed field tests absolute reducibility.** In dimension two, `ρ` has
an absolute invariant line on `H` exactly when the restriction of `ρ` to `H` has an invariant line
after extension of scalars to any algebraically closed extension `K` of `k`. -/
theorem hasAbsoluteInvariantLineOn_iff_hasInvariantLine_map (hn : Fintype.card n = 2)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K] :
    ρ.HasAbsoluteInvariantLineOn H ↔
      ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype)).HasInvariantLine := by
  rw [hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible hn,
    hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn]

/-- **Extension of the coefficient field.** In dimension two, extending the scalars of `ρ` to a
field extension `K` of `k` does not change whether it has an absolute invariant line on a
subgroup. -/
@[simp]
theorem hasAbsoluteInvariantLineOn_map_iff (hn : Fintype.card n = 2) {K : Type*} [Field K]
    [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp ρ).HasAbsoluteInvariantLineOn H ↔
      ρ.HasAbsoluteInvariantLineOn H := by
  rw [hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible hn,
    hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible hn, comp_assoc,
    Representation.isAbsolutelyIrreducible_ofGL_map_iff]

/-- **Absolute reducibility on the whole group.** In dimension two, `ρ` has an absolute invariant
line on `⊤` exactly when it is not absolutely irreducible. -/
theorem hasAbsoluteInvariantLineOn_top_iff (hn : Fintype.card n = 2) :
    ρ.HasAbsoluteInvariantLineOn ⊤ ↔ ¬ (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  rw [hasAbsoluteInvariantLineOn_iff_not_isAbsolutelyIrreducible hn, Representation.ofGL_comp,
    isAbsolutelyIrreducible_comp_surjective_iff _ fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩]

end FinTwo

end MonoidHom
