/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarTwist
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL

/-!
# Absolute reducibility of a matrix representation on a subgroup

Let `ρ : G →* GL(n, k)` be a matrix representation over a field `k` and `H` a subgroup of `G`.
Then `ρ` is *(absolutely) reducible on `H`*, `ρ.IsReducibleOn H`, if after extension of scalars
to the algebraic closure `k^alg` some line of `(k^alg)ⁿ` is invariant under every `ρ h` with
`h ∈ H`. For a two-dimensional residual Galois representation `ρ₀ : G_ℚ → GL₂(k)` this is how
local reducibility is tested: at a decomposition group `D_Q`, at an inertia group `I_Q`, or on all
of `G_ℚ`. The minimality conditions of Calegari–Geraghty distinguish a ramified prime at which
`ρ₀` is reducible on `D_Q` (where the inertia invariants should be a direct summand) from a
*vexing* prime, at which `ρ₀` is not reducible on `D_Q` but is reducible on `I_Q`.

In dimension two a proper nonzero subrepresentation is a line, so reducibility on `H` is the
failure of absolute irreducibility of the restriction of `ρ` to `H`
(`MonoidHom.isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL`). Consequently the algebraic
closure `k^alg` may be replaced by any algebraically closed extension of `k`, and the predicate is
unchanged by every extension of the coefficient field. In arbitrary dimension an invariant line
still survives every such extension.

The predicate is antitone in `H`. In positive dimension it holds on every subgroup acting
trivially, in particular on `⊥`, where every line is invariant, and on every subgroup with
commutative image. It is unchanged by conjugating `ρ` by an invertible matrix, by twisting `ρ`
by a character, and by conjugating `H` by an element of `G`; the last gives its independence of the
choice of a prime above `ℓ` at decomposition and inertia groups. Two anticommuting values on `H`
exclude it away from characteristic `2`.

## Main definitions

* `MonoidHom.IsReducibleOn ρ H`: some line of `(k^alg)ⁿ` is invariant under every `ρ h`, `h ∈ H`.

## Main results

* `MonoidHom.isReducibleOn_iff_hasInvariantLine`, `MonoidHom.isReducibleOn_iff`,
  `MonoidHom.isReducibleOn_iff_exists_mulVec_eq_smul`: the definition as an invariant line over
  `k^alg`, with invariance unfolded, and as a common eigenvector over `k^alg`.
* `MonoidHom.isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL`: in dimension two, reducibility
  on `H` is the failure of absolute irreducibility of `ρ` restricted to `H`;
  `MonoidHom.not_isReducibleOn_top_iff` is the global case.
* `MonoidHom.IsReducibleOn.hasInvariantLine_map`,
  `MonoidHom.isReducibleOn_iff_hasInvariantLine_map`: reducibility gives an invariant line over
  every algebraically closed extension of `k`, and in dimension two any such extension may replace
  `k^alg`.
* `MonoidHom.IsReducibleOn.map`, `MonoidHom.isReducibleOn_map_iff`: extending the coefficient
  field preserves reducibility, and in dimension two also reflects it.
* `MonoidHom.IsReducibleOn.mono`, `MonoidHom.isReducibleOn_of_le_ker`,
  `MonoidHom.isReducibleOn_bot`, `MonoidHom.isReducibleOn_of_isMulCommutative`: smaller
  subgroups, trivially acting subgroups and subgroups with commutative image.
* `MonoidHom.isReducibleOn_conj_iff`, `MonoidHom.isReducibleOn_scalarTwist_iff`: invariance under
  change of basis and under twisting by a character.
* `MonoidHom.isReducibleOn_map_conj_iff`, `MonoidHom.isReducibleOn_stabilizer_smul_iff`,
  `MonoidHom.isReducibleOn_inertia_smul_iff`: invariance under conjugating the subgroup, in
  particular under moving a prime `Q` to `σ • Q` at its decomposition and inertia groups.
* `MonoidHom.isReducibleOn_of_forall_isDiag`, `MonoidHom.not_isReducibleOn_of_mul_eq_neg_mul`:
  diagonal values on `H` give reducibility; anticommuting values exclude it.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, §3.1 and Definition 3.1.
* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1.
-/

public section

open Matrix Module
open scoped Pointwise

namespace MonoidHom

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- A matrix representation `ρ : G →* GL(n, k)` is **(absolutely) reducible on the subgroup `H`**
if, after extension of scalars to the algebraic closure `k^alg` of `k`, some one-dimensional
subspace of `(k^alg)ⁿ` is invariant under every `ρ h` with `h ∈ H`. -/
def IsReducibleOn (ρ : G →* GL n k) (H : Subgroup G) : Prop :=
  ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
    (ρ.comp H.subtype)).HasInvariantLine

variable {ρ : G →* GL n k} {H H' : Subgroup G}

/-- `ρ` is reducible on `H` exactly when the extension of scalars of `ρ` to `k^alg`, restricted to
`H`, has an invariant line. -/
theorem isReducibleOn_iff_hasInvariantLine :
    ρ.IsReducibleOn H ↔ ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
      (ρ.comp H.subtype)).HasInvariantLine :=
  Iff.rfl

/-- `ρ` is reducible on `H` exactly when some line `W` of `(k^alg)ⁿ` is carried into itself by the
matrix of every `ρ h`, `h ∈ H`, with entries mapped to `k^alg`. -/
theorem isReducibleOn_iff :
    ρ.IsReducibleOn H ↔ ∃ W : Submodule (AlgebraicClosure k) (n → AlgebraicClosure k),
      finrank (AlgebraicClosure k) W = 1 ∧ ∀ g ∈ H, ∀ w ∈ W,
        (ρ g : Matrix n n k).map (algebraMap k (AlgebraicClosure k)) *ᵥ w ∈ W := by
  simp [isReducibleOn_iff_hasInvariantLine, hasInvariantLine_iff]

/-- `ρ` is reducible on `H` exactly when the matrices of all `ρ h`, `h ∈ H`, with entries mapped
to `k^alg`, have a common eigenvector. -/
theorem isReducibleOn_iff_exists_mulVec_eq_smul :
    ρ.IsReducibleOn H ↔ ∃ v : n → AlgebraicClosure k, v ≠ 0 ∧ ∀ g ∈ H,
      ∃ c : AlgebraicClosure k,
        (ρ g : Matrix n n k).map (algebraMap k (AlgebraicClosure k)) *ᵥ v = c • v := by
  simp [isReducibleOn_iff_hasInvariantLine, hasInvariantLine_iff_exists_mulVec_eq_smul]

/-- An invariant line over `k` itself gives reducibility on `H`. -/
theorem HasInvariantLine.isReducibleOn (h : (ρ.comp H.subtype).HasInvariantLine) :
    ρ.IsReducibleOn H :=
  isReducibleOn_iff_hasInvariantLine.2 (h.map _)

/-- **Reducibility passes to smaller subgroups.** -/
theorem IsReducibleOn.mono (h : ρ.IsReducibleOn H) (hH : H' ≤ H) : ρ.IsReducibleOn H' := by
  rw [isReducibleOn_iff_hasInvariantLine] at h ⊢
  simpa only [comp_assoc, Subgroup.subtype_comp_inclusion] using h.comp (Subgroup.inclusion hH)

/-- On the whole group, reducibility is an invariant line of the extension of scalars of `ρ` to
`k^alg`. -/
theorem isReducibleOn_top_iff :
    ρ.IsReducibleOn ⊤ ↔
      ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp ρ).HasInvariantLine := by
  simp [isReducibleOn_iff_exists_mulVec_eq_smul, hasInvariantLine_iff_exists_mulVec_eq_smul]

/-- **A trivially acting subgroup is reducible**, in positive dimension: every line is
invariant. -/
theorem isReducibleOn_of_le_ker [Nonempty n] (hH : H ≤ ρ.ker) : ρ.IsReducibleOn H := by
  have hρ : ρ.comp H.subtype = 1 := ext fun g ↦ mem_ker.1 (hH g.property)
  rw [isReducibleOn_iff_hasInvariantLine, hρ, comp_one]
  exact hasInvariantLine_one

/-- The trivial subgroup is reducible, in positive dimension. -/
@[simp]
theorem isReducibleOn_bot [Nonempty n] : ρ.IsReducibleOn ⊥ :=
  isReducibleOn_of_le_ker bot_le

/-- **A subgroup with commutative image is reducible**, in positive dimension: the commuting
values of `ρ` on `H` have a joint eigenvector over `k^alg`, which spans an invariant line. -/
theorem isReducibleOn_of_isMulCommutative [Nonempty n] (hH : IsMulCommutative (H.map ρ)) :
    ρ.IsReducibleOn H := by
  rw [isReducibleOn_iff_hasInvariantLine]
  refine hasInvariantLine_of_pairwise_commute fun g h _ ↦ ?_
  have hgh : Commute (⟨ρ g, Subgroup.mem_map_of_mem ρ g.property⟩ : H.map ρ)
      ⟨ρ h, Subgroup.mem_map_of_mem ρ h.property⟩ := mul_comm' _ _
  exact (Submonoid.commute_coe_coe.2 hgh).map
    (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)))

/-- Diagonal values on `H` give reducibility on `H`, in positive dimension. -/
theorem isReducibleOn_of_forall_isDiag [Nonempty n]
    (hρ : ∀ g ∈ H, (ρ g : Matrix n n k).IsDiag) : ρ.IsReducibleOn H :=
  isReducibleOn_iff_hasInvariantLine.2 <| hasInvariantLine_of_forall_isDiag fun g ↦ by
    simpa using (hρ g g.property).map (f := algebraMap k (AlgebraicClosure k)) (map_zero _)

/-- **Anticommuting values exclude reducibility.** If two values of `ρ` on `H` anticommute,
`ρ g * ρ h = -(ρ h * ρ g)`, and `2 ≠ 0` in `k`, then `ρ` is not reducible on `H`. -/
theorem not_isReducibleOn_of_mul_eq_neg_mul (h2 : (2 : k) ≠ 0) {g h : G} (hg : g ∈ H)
    (hh : h ∈ H) (hgh : (ρ g : Matrix n n k) * ρ h = -((ρ h : Matrix n n k) * ρ g)) :
    ¬ ρ.IsReducibleOn H := by
  rw [isReducibleOn_iff_hasInvariantLine]
  refine not_hasInvariantLine_of_mul_eq_neg_mul (g := ⟨g, hg⟩) (h := ⟨h, hh⟩) ?_ ?_
  · rwa [← map_ofNat (algebraMap k (AlgebraicClosure k)), ne_eq,
      FaithfulSMul.algebraMap_eq_zero_iff]
  · simp only [comp_apply, Subgroup.subtype_apply, GeneralLinearGroup.val_map_apply,
      ← RingHom.mapMatrix_apply, ← map_mul, hgh, map_neg]

/-- **Reducibility gives an invariant line over every algebraically closed extension.** If `ρ` is
reducible on `H`, then for every algebraically closed field `K` with `[Algebra k K]` the extension
of scalars of `ρ` to `K`, restricted to `H`, has an invariant line: embed `k^alg` into `K` over
`k` and carry the invariant line along the embedding. -/
theorem IsReducibleOn.hasInvariantLine_map (h : ρ.IsReducibleOn H) {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] :
    ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype)).HasInvariantLine := by
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have hρ : (GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype) =
      (GeneralLinearGroup.map (φ : AlgebraicClosure k →+* K)).comp
        ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp (ρ.comp H.subtype)) := by
    ext g i j
    simp
  rw [hρ]
  exact (isReducibleOn_iff_hasInvariantLine.1 h).map _

section AbsolutelyIrreducible

/-- **Reducibility rules out absolute irreducibility**, in dimension at least two: if `ρ` is
reducible on `H`, then its restriction to `H` is not absolutely irreducible. -/
theorem IsReducibleOn.not_isAbsolutelyIrreducible_ofGL (h : ρ.IsReducibleOn H)
    (hn : 1 < Fintype.card n) :
    ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible := by
  rw [← Representation.isAbsolutelyIrreducible_ofGL_map_iff (K := AlgebraicClosure k)]
  exact (isReducibleOn_iff_hasInvariantLine.1 h).not_isAbsolutelyIrreducible_ofGL hn

/-- **Reducibility in dimension two is the failure of absolute irreducibility.** A
two-dimensional matrix representation `ρ` is reducible on `H` exactly when its restriction to `H`
is not absolutely irreducible. -/
theorem isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL (hn : Fintype.card n = 2) :
    ρ.IsReducibleOn H ↔
      ¬ (Representation.ofGL (ρ.comp H.subtype)).IsAbsolutelyIrreducible :=
  isReducibleOn_iff_hasInvariantLine.trans
    (hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn)

/-- **Global absolute irreducibility in dimension two.** A two-dimensional matrix representation
is not reducible on the whole group exactly when it is absolutely irreducible. -/
theorem not_isReducibleOn_top_iff (hn : Fintype.card n = 2) :
    ¬ ρ.IsReducibleOn ⊤ ↔ (Representation.ofGL ρ).IsAbsolutelyIrreducible := by
  rw [isReducibleOn_top_iff, hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn,
    not_not]

/-- **Any algebraically closed field tests reducibility in dimension two.** For an algebraically
closed extension `K` of `k`, a two-dimensional `ρ` is reducible on `H` exactly when its extension
of scalars to `K`, restricted to `H`, has an invariant line. The forward direction holds in every
dimension: it is `MonoidHom.IsReducibleOn.hasInvariantLine_map`. -/
theorem isReducibleOn_iff_hasInvariantLine_map (hn : Fintype.card n = 2) {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] :
    ρ.IsReducibleOn H ↔
      ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp H.subtype)).HasInvariantLine := by
  refine ⟨fun h ↦ h.hasInvariantLine_map, fun h ↦ ?_⟩
  rw [isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL hn]
  exact (hasInvariantLine_map_iff_not_isAbsolutelyIrreducible_ofGL hn).1 h

end AbsolutelyIrreducible

section Map

variable {K : Type*} [Field K]

/-- **Reducibility survives extension of the coefficient field.** If `ρ` is reducible on `H`, then
so is its extension of scalars along any homomorphism of fields `f : k →+* K`. -/
theorem IsReducibleOn.map (h : ρ.IsReducibleOn H) (f : k →+* K) :
    ((GeneralLinearGroup.map f).comp ρ).IsReducibleOn H := by
  -- View `K^alg` as an algebraically closed extension of `k` through `f`.
  let : Algebra k (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp f).toAlgebra
  have hρ : (GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K))).comp
      (((GeneralLinearGroup.map f).comp ρ).comp H.subtype) =
      (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure K))).comp (ρ.comp H.subtype) := by
    ext g i j
    simp [RingHom.algebraMap_toAlgebra]
  rw [isReducibleOn_iff_hasInvariantLine, hρ]
  exact h.hasInvariantLine_map

/-- **Extension of the coefficient field does not change reducibility in dimension two.** For a
homomorphism of fields `f : k →+* K`, the extension of scalars of a two-dimensional `ρ` along `f`
is reducible on `H` exactly when `ρ` is. -/
theorem isReducibleOn_map_iff (hn : Fintype.card n = 2) (f : k →+* K) :
    ((GeneralLinearGroup.map f).comp ρ).IsReducibleOn H ↔ ρ.IsReducibleOn H := by
  let : Algebra k K := f.toAlgebra
  rw [← RingHom.algebraMap_toAlgebra f, isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL hn,
    isReducibleOn_iff_not_isAbsolutelyIrreducible_ofGL hn, comp_assoc,
    Representation.isAbsolutelyIrreducible_ofGL_map_iff]

end Map

section Invariance

/-- **Reducibility is invariant under change of basis.** Conjugating `ρ` by an invertible matrix
`P` does not change whether it is reducible on `H`. -/
@[simp]
theorem isReducibleOn_conj_iff (P : GL n k) :
    ((MulAut.conj P : GL n k →* GL n k).comp ρ).IsReducibleOn H ↔ ρ.IsReducibleOn H := by
  have hconj : (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
      (((MulAut.conj P : GL n k →* GL n k).comp ρ).comp H.subtype) =
      (MulAut.conj (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)) P) :
        GL n (AlgebraicClosure k) →* GL n (AlgebraicClosure k)).comp
        ((GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp
          (ρ.comp H.subtype)) := by
    ext g : 1
    simp
  rw [isReducibleOn_iff_hasInvariantLine, hconj, hasInvariantLine_conj_iff,
    isReducibleOn_iff_hasInvariantLine]

/-- **Reducibility is invariant under twisting.** Twisting `ρ` by a character `η : G →* kˣ` does
not change whether it is reducible on `H`. -/
@[simp]
theorem isReducibleOn_scalarTwist_iff (η : G →* kˣ) :
    (η.scalarTwist ρ).IsReducibleOn H ↔ ρ.IsReducibleOn H := by
  rw [isReducibleOn_iff_hasInvariantLine, scalarTwist_comp, map_comp_scalarTwist,
    hasInvariantLine_scalarTwist_iff, isReducibleOn_iff_hasInvariantLine]

/-- **Reducibility is invariant under conjugating the subgroup.** `ρ` is reducible on
`σ H σ⁻¹` exactly when it is reducible on `H`: restricted to `σ H σ⁻¹` and pulled back to `H`
along `h ↦ σ h σ⁻¹`, the representation `ρ` becomes the conjugate of its restriction to `H` by
`ρ σ`. -/
@[simp]
theorem isReducibleOn_map_conj_iff (σ : G) :
    ρ.IsReducibleOn (H.map (MulAut.conj σ : G →* G)) ↔ ρ.IsReducibleOn H := by
  rw [isReducibleOn_iff_hasInvariantLine, isReducibleOn_iff_hasInvariantLine, ← comp_assoc,
    ← comp_assoc]
  -- Write `ρ'` for the extension of scalars of `ρ` to `k^alg`.
  set ρ' := (GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k))).comp ρ
  let e := (MulAut.conj σ).subgroupMap H
  have he : (ρ'.comp (H.map (MulAut.conj σ : G →* G)).subtype).comp (e : H →* _) =
      (MulAut.conj (ρ' σ) : GL n (AlgebraicClosure k) →* GL n (AlgebraicClosure k)).comp
        (ρ'.comp H.subtype) := by
    ext g : 1
    simp [e]
  rw [← hasInvariantLine_conj_iff (ρ' σ) (ρ := ρ'.comp H.subtype), ← he]
  refine ⟨fun h ↦ h.comp _, fun h ↦ ?_⟩
  have h' := h.comp (e.symm : H.map (MulAut.conj σ : G →* G) →* H)
  rwa [comp_assoc, MulEquiv.toMonoidHom_comp_toMonoidHom_symm, comp_id] at h'

/-- **Reducibility at decomposition groups does not depend on the chosen point.** For an action
of `G` on `X`, `ρ` is reducible on the stabilizer of `σ • x` exactly when it is reducible on the
stabilizer of `x`; for primes `Q` above `ℓ` these are the decomposition groups `D_{σ Q}` and
`D_Q`. -/
theorem isReducibleOn_stabilizer_smul_iff {X : Type*} [MulAction G X] (σ : G) (x : X) :
    ρ.IsReducibleOn (MulAction.stabilizer G (σ • x)) ↔
      ρ.IsReducibleOn (MulAction.stabilizer G x) := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe,
    isReducibleOn_map_conj_iff]

/-- **Reducibility at inertia groups does not depend on the chosen prime.** For an action of `G`
on a ring `R` and an ideal `Q`, `ρ` is reducible on the inertia group of `σ • Q` exactly when it
is reducible on the inertia group of `Q`. -/
theorem isReducibleOn_inertia_smul_iff {R : Type*} [Ring R] [MulSemiringAction G R] (σ : G)
    (Q : Ideal R) :
    ρ.IsReducibleOn ((σ • Q).inertia G) ↔ ρ.IsReducibleOn (Q.inertia G) := by
  rw [Ideal.inertia_smul, isReducibleOn_map_conj_iff]

end Invariance

end MonoidHom
