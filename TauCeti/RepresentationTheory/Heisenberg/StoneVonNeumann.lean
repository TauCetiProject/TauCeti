/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm
public import TauCeti.RepresentationTheory.Character.FullyRamified

/-!
# The finite Stone–von Neumann theorem

Let `ω` be an alternating left-separating (for instance nondegenerate) form on a finite vector
space `V` over a finite field `k` with `2 ≠ 0`, and let `H(V) = LinearMap.BilinForm.Heisenberg ω`
be its Heisenberg group, with law `(t, v)(s, w) = (t + s + ω(v, w) / 2, v + w)`. Fix a nontrivial
additive character `ψ : k → K` with values in an algebraically closed field `K` of characteristic
zero, such as `ℂ`. The **finite Stone–von Neumann theorem** says that the irreducible
representations of `H(V)` on which each central element `(t, 0)` acts by the scalar `ψ(t)` are
controlled by `ψ` alone:

* such a representation has dimension `d` with `d² = |V|`;
* its character vanishes off the centre `{(t, 0)}` (on the centre it is `d · ψ(t)`, as for any
  element acting by a scalar, `Representation.character_eq_finrank_mul_of_apply_eq_smul`);
* any two such representations are equivalent;
* every finite-dimensional representation on which `(t, 0)` acts by `ψ(t)` has dimension `d`
  times the dimension of its space of intertwiners from the irreducible one (isotypy in dimension
  form).

These are the statements of the fully ramified theorem
(`TauCeti.RepresentationTheory.Character.FullyRamified`) for `J = H(V)`, its subgroup
`H = {(t, 0)}` and the character `θ(t, 0) = ψ(t)`
(`LinearMap.BilinForm.heisenbergCentralChar`). The hypotheses of that theorem hold: the commutator
of `(t, v)` and `(s, w)` is `(ω(v, w), 0)`, which lies in `H`; it is trivial for `w = 0`, so `H` is
central and `θ` is invariant under conjugation; and for `v ≠ 0` the functional `ω(v, ·)` is onto
`k`, so some `w` has `ψ(ω(v, w)) ≠ 1`
(`LinearMap.BilinForm.IsAlt.isFullyRamified_heisenbergCentralChar`). The index of `H` is `|V|`.
No injectivity of `ψ` is used, so `k` need not be a prime field.

Existence of such a representation is not part of the statement: the Schrödinger model on the
functions `X → K` of a polarization `V = X × X*` realizes it.

## Main definitions

* `LinearMap.BilinForm.heisenbergCentralChar ω ψ`: the character `(t, 0) ↦ ψ(t)` of the
  subgroup `{(t, 0)}` of `H(V)`, with values in `Kˣ`.

## Main results

* `LinearMap.BilinForm.IsAlt.isFullyRamified_heisenbergCentralChar`: the central character `ψ`
  of `H(V)` is fully ramified.
* `LinearMap.BilinForm.IsAlt.heisenberg_finrank_sq_eq_card`: `d² = |V|`.
* `LinearMap.BilinForm.IsAlt.heisenberg_character_eq_zero`: the character vanishes off the
  centre.
* `LinearMap.BilinForm.IsAlt.heisenberg_nonempty_equiv`: uniqueness up to equivalence.
* `LinearMap.BilinForm.IsAlt.heisenberg_finrank_eq_finrank_mul_finrank_intertwiningMap`: every
  finite-dimensional representation with central character `ψ` has dimension
  `d · dim Hom(ρ, σ)` (isotypy in dimension form).

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite
  field*, J. Lie Theory 12 (2002), 15–30, Lemma 2.1 and the remark after it.
* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic* (2025), arXiv:2501.18553, Lemma 3.3.1.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6, for fully ramified characters.
-/

public section

open Module Multiplicative Representation TauCeti
open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {k V K : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The **central character** `(t, 0) ↦ ψ(t)` of the Heisenberg group `H(V)`: the character of
its subgroup `{(t, 0)}`, the image of `TauCeti.FactorSet.inl`, read off from an additive
character `ψ` of `k`. -/
noncomputable def heisenbergCentralChar [Monoid K] (ω : BilinForm k V) (ψ : AddChar k K) :
    (FactorSet.inl ω.heisenbergFactorSet).range →* Kˣ :=
  ψ.toMonoidHom.toHomUnits.comp
    (MonoidHom.ofInjective (FactorSet.inl_injective ω.heisenbergFactorSet)).symm.toMonoidHom

/-- The central character takes the value `ψ(t)` at `(t, 0)`. -/
@[simp]
theorem heisenbergCentralChar_inl [Monoid K] (ω : BilinForm k V) (ψ : AddChar k K)
    (t : Multiplicative k) :
    (ω.heisenbergCentralChar ψ ⟨FactorSet.inl _ t, t, rfl⟩ : K) = ψ t.toAdd := by
  have : (MonoidHom.ofInjective (FactorSet.inl_injective ω.heisenbergFactorSet)).symm
      ⟨FactorSet.inl _ t, t, rfl⟩ = t :=
    (MonoidHom.ofInjective (FactorSet.inl_injective _)).symm_apply_apply t
  simp [heisenbergCentralChar, this]

variable [Field K] {ω : BilinForm k V} {ψ : AddChar k K}

/-- A representation in which every `(t, 0)` acts by `ψ(t)` is one in which the subgroup
`{(t, 0)}` acts by the character `LinearMap.BilinForm.heisenbergCentralChar ω ψ`. -/
private theorem apply_eq_heisenbergCentralChar_smul {E : Type*} [AddCommGroup E] [Module K E]
    {ρ : Representation K ω.Heisenberg E}
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (h : (FactorSet.inl ω.heisenbergFactorSet).range) (ξ : E) :
    ρ h ξ = (ω.heisenbergCentralChar ψ h : K) • ξ := by
  obtain ⟨_, t, rfl⟩ := h
  simpa using hρ t.toAdd ξ

namespace IsAlt

/-- **The central character of `H(V)` is fully ramified.** For an alternating left-separating
form `ω` with `2 ≠ 0` in `k` and a nontrivial additive character `ψ`, every commutator of `H(V)`
lies in the subgroup `{(t, 0)}`, this subgroup is central, so its character is invariant under
conjugation, and every `(t, v)` with `v ≠ 0` has a commutator `(ω(v, w), 0)` on which `ψ` is
nontrivial. -/
theorem isFullyRamified_heisenbergCentralChar (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1) :
    (ω.heisenbergCentralChar ψ).IsFullyRamified where
  commutator_mem g x := by
    rw [← commutatorElement_def, hω.heisenberg_commutatorElement_eq_inl h2]
    exact ⟨_, rfl⟩
  apply_commutator_eq_one g h := by
    obtain ⟨_, t, rfl⟩ := h
    simp_rw [← commutatorElement_def, hω.heisenberg_commutatorElement_eq_inl h2]
    simp only [FactorSet.inl_right, toAdd_one, map_zero, ofAdd_zero, map_one]
    exact map_one (ω.heisenbergCentralChar ψ)
  exists_ne_one g hg := by
    have hv : g.right.toAdd ≠ 0 := by
      rwa [FactorSet.mem_range_inl_iff, ← toAdd_eq_zero] at hg
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
    obtain ⟨w, hw⟩ : ∃ w, ω g.right.toAdd w ≠ 0 := by
      by_contra! h
      exact hv (hsep _ h)
    refine ⟨⟨1, ofAdd ((a / ω g.right.toAdd w) • w)⟩, fun h1 ↦ ha ?_⟩
    have hcomm : g * ⟨1, ofAdd ((a / ω g.right.toAdd w) • w)⟩ * g⁻¹ *
        ⟨1, ofAdd ((a / ω g.right.toAdd w) • w)⟩⁻¹ = FactorSet.inl _ (ofAdd a) := by
      rw [← commutatorElement_def, hω.heisenberg_commutatorElement_eq_inl h2]
      simp [div_mul_cancel₀ _ hw]
    have := congrArg Units.val h1
    simp_rw [hcomm] at this
    simpa using this

variable [Finite k] [Finite V] {E E' : Type*} [AddCommGroup E] [Module K E] [AddCommGroup E']
  [Module K E']

/-- **Finite Stone–von Neumann: dimension.** An irreducible representation of `H(V)` over an
algebraically closed field of characteristic zero on which every `(t, 0)` acts by `ψ(t)`, for a
nontrivial `ψ`, has dimension `d` with `d² = |V|`. -/
theorem heisenberg_finrank_sq_eq_card [IsAlgClosed K] [CharZero K] (hω : ω.IsAlt)
    (h2 : (2 : k) ≠ 0) (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1)
    (ρ : Representation K ω.Heisenberg E) [ρ.IsIrreducible]
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    finrank K E ^ 2 = Nat.card V := by
  rw [← Nat.card_congr (toAdd (α := V)), ← ω.heisenbergFactorSet.groupExtension.index_range_inl,
    FactorSet.groupExtension_inl]
  exact (hω.isFullyRamified_heisenbergCentralChar h2 hsep hψ).finrank_sq_eq_index ρ
    (apply_eq_heisenbergCentralChar_smul hρ)

omit [Finite k] [Finite V] in
/-- **Finite Stone–von Neumann: the character.** In a representation of `H(V)` on which every
`(t, 0)` acts by `ψ(t)`, for a nontrivial `ψ`, the character vanishes at every `(t, v)` with
`v ≠ 0`. -/
theorem heisenberg_character_eq_zero (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1) (ρ : Representation K ω.Heisenberg E)
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) {g : ω.Heisenberg}
    (hg : g.right ≠ 1) : ρ.character g = 0 := by
  refine (hω.isFullyRamified_heisenbergCentralChar h2 hsep hψ).character_eq_zero_of_notMem ρ
    (apply_eq_heisenbergCentralChar_smul hρ) ?_
  rwa [FactorSet.mem_range_inl_iff]

/-- **Finite Stone–von Neumann: uniqueness.** Over a field of characteristic zero, two irreducible
representations of `H(V)` on which every `(t, 0)` acts by the same nontrivial `ψ(t)` are
equivalent. -/
theorem heisenberg_nonempty_equiv [CharZero K] (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1)
    (ρ : Representation K ω.Heisenberg E) [ρ.IsIrreducible]
    (σ : Representation K ω.Heisenberg E') [σ.IsIrreducible]
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hσ : ∀ (t : k) (ξ : E'), σ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    Nonempty (ρ.Equiv σ) :=
  (hω.isFullyRamified_heisenbergCentralChar h2 hsep hψ).nonempty_equiv ρ σ
    (apply_eq_heisenbergCentralChar_smul hρ) (apply_eq_heisenbergCentralChar_smul hσ)

/-- **Finite Stone–von Neumann: isotypy.** Over an algebraically closed field of characteristic
zero, let `ρ` be an irreducible and `σ` a finite-dimensional representation of `H(V)`, on both of
which every `(t, 0)` acts by `ψ(t)`, for a nontrivial `ψ`. Then `σ` has dimension
`dim ρ · dim Hom(ρ, σ)`, the dimension of a sum of copies of `ρ`. -/
theorem heisenberg_finrank_eq_finrank_mul_finrank_intertwiningMap [IsAlgClosed K] [CharZero K]
    (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0) (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1)
    (ρ : Representation K ω.Heisenberg E) [ρ.IsIrreducible]
    (σ : Representation K ω.Heisenberg E') [FiniteDimensional K E']
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (hσ : ∀ (t : k) (ξ : E'), σ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    finrank K E' = finrank K E * finrank K (IntertwiningMap ρ σ) :=
  (hω.isFullyRamified_heisenbergCentralChar h2 hsep hψ)
    |>.finrank_eq_finrank_mul_finrank_intertwiningMap ρ σ (apply_eq_heisenbergCentralChar_smul hρ)
      (apply_eq_heisenbergCentralChar_smul hσ)

end IsAlt

end LinearMap.BilinForm
