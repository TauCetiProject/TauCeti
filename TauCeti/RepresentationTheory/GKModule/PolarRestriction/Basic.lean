/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Polar restrictions: definition

Let `K` act on a Lie algebra `𝔤` through `Ad`. Let `𝔤 = 𝔨 ⊕ 𝔭` be the Cartan decomposition of a real
reductive group, `𝔞` a maximal abelian subspace of `𝔭`, `π : 𝔤 → 𝔤` the projection onto `𝔭` and
`r : 𝔤 → 𝔞` the orthogonal projection for an invariant form, which also identifies `S(𝔤)` with the
polynomial functions on `𝔤`. Two properties of this situation enter Harish-Chandra's finiteness
theorem for `(𝔤, K)`-modules.

* `S(𝔞)` is integral over the image of the invariants `S(𝔤)^{𝔤, K}`.
* If all `K`-translates of a polynomial function `p` vanish on `𝔞`, then `p` vanishes on `𝔭`. This
  follows from `Ad(K) 𝔞 = 𝔭`.

`Representation.IsPolarRestriction Ad r π` records these two properties for arbitrary linear maps
`r : 𝔤 → Q` and `π : 𝔤 → 𝔤`. This file verifies it only for `Q = 0`, `π = 0`. It is proved for the
fixed subgroup `K` of a Cartan involution of a real reductive group in
`TauCeti/RepresentationTheory/GKModule/PolarRestriction/RealReductive.lean`, and the finiteness
theorem is deduced from it in
`TauCeti/RepresentationTheory/GKModule/PolarRestriction/Finiteness.lean`.

## Main definitions

* `Representation.symmetricAlgebraAdjointInvariants Ad`: the algebra `S(𝔤)^{𝔤, K}`.
* `Representation.IsPolarRestriction Ad r π`: the two properties above.

## Main statements

* `Representation.decompose_mem_symmetricAlgebraAdjointInvariants`: the homogeneous components of an
  invariant element are invariant.
* `Representation.isPolarRestriction_zero`: the case `𝔨 = 𝔤`.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.4.
-/

public section

open TauCeti.SymmetricAlgebra

namespace Representation

variable {k 𝔤 K : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]

/-- The subalgebra `S(𝔤)^{𝔤, K}` of the symmetric algebra: the elements invariant under both the
adjoint action of `𝔤` and the action `Ad` of `K`. -/
noncomputable def symmetricAlgebraAdjointInvariants (Ad : Representation k K 𝔤) :
    Subalgebra k (SymmetricAlgebra k 𝔤) :=
  Ad.symmetricAlgebraInvariants ⊓ lieInvariants k 𝔤 𝔤

/-- An element of `S(𝔤)` lies in `Ad.symmetricAlgebraAdjointInvariants` exactly when it is invariant
under `K` and under `𝔤`. -/
@[simp]
theorem mem_symmetricAlgebraAdjointInvariants {Ad : Representation k K 𝔤}
    {p : SymmetricAlgebra k 𝔤} : p ∈ Ad.symmetricAlgebraAdjointInvariants ↔
      p ∈ Ad.symmetricAlgebraInvariants ∧ p ∈ lieInvariants k 𝔤 𝔤 :=
  Iff.rfl

/-- The homogeneous components of an invariant element are invariant. -/
theorem decompose_mem_symmetricAlgebraAdjointInvariants {Ad : Representation k K 𝔤}
    {p : SymmetricAlgebra k 𝔤} (hp : p ∈ Ad.symmetricAlgebraAdjointInvariants) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule k 𝔤) p n : SymmetricAlgebra k 𝔤) ∈
      Ad.symmetricAlgebraAdjointInvariants :=
  ⟨Ad.isHomogeneous_symmetricAlgebraInvariants n hp.1, decompose_mem_lieInvariants hp.2 n⟩

/-- **Polar restrictions.** Linear maps `r : 𝔤 → Q` and `π : 𝔤 → 𝔤` form a polar restriction for an
action `Ad` of `K` on `𝔤` if `S(Q)` is integral over the image of `S(𝔤)^{𝔤, K}`, and if `S(π) p = 0`
for each `p` in `S(𝔤)` whose `K`-translates all vanish under `S(r)`.

The motivating example comes from a real reductive group: `π` is the projection onto the summand `𝔭`
of a Cartan decomposition and `r` the orthogonal projection onto a maximal abelian subspace `𝔞` of
`𝔭`. That such a group has a polar restriction is
`TauCeti.Lie.CartanInvolution.exists_isPolarRestriction_adjointRepresentation`. An invariant form
identifies `S(𝔤)` with the polynomial functions on `𝔤`, and `S(r)` and `S(π)` with their
restrictions to `𝔞` and to `𝔭`; the second condition holds because the `K`-translates of `𝔞`
cover `𝔭`; it says only that they are Zariski dense in `𝔭`. -/
structure IsPolarRestriction {Q : Type*} [AddCommGroup Q] [Module k Q] (Ad : Representation k K 𝔤)
    (r : 𝔤 →ₗ[k] Q) (π : 𝔤 →ₗ[k] 𝔤) : Prop where
  /-- `S(Q)` is integral over the image of the invariants. -/
  isIntegral : Algebra.IsIntegral
    (Ad.symmetricAlgebraAdjointInvariants.map (SymmetricAlgebra.map k r)) (SymmetricAlgebra k Q)
  /-- An element whose translates vanish under `S(r)` vanishes under `S(π)`. -/
  map_eq_zero (p : SymmetricAlgebra k 𝔤) :
    (∀ g, SymmetricAlgebra.map k r (Ad.symmetricAlgebra g p) = 0) → SymmetricAlgebra.map k π p = 0

/-- **The case `𝔨 = 𝔤`.** If `Q = 0`, then the zero maps `𝔤 → Q` and `𝔤 → 𝔤` form a polar
restriction. -/
theorem isPolarRestriction_zero (Ad : Representation k K 𝔤) (Q : Type*) [AddCommGroup Q]
    [Module k Q] [Subsingleton Q] : IsPolarRestriction Ad (0 : 𝔤 →ₗ[k] Q) 0 where
  isIntegral := ⟨fun x ↦ by
    obtain ⟨c, rfl⟩ := (SymmetricAlgebra.algebraMap_bijective_of_subsingleton k Q).surjective x
    exact (isIntegral_algebraMap (R := k)).tower_top⟩
  map_eq_zero p hp := by
    have h : (0 : 𝔤 →ₗ[k] 𝔤) = (0 : Q →ₗ[k] 𝔤) ∘ₗ (0 : 𝔤 →ₗ[k] Q) := by simp
    have hp1 := hp 1
    rw [map_one, one_apply_eq_self] at hp1
    rw [h, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply, hp1, map_zero]

end Representation
