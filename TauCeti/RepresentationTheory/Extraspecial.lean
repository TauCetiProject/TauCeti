/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PGroup.Extraspecial
public import TauCeti.RepresentationTheory.Character.FullyRamified
import TauCeti.RepresentationTheory.Irreducible

/-!
# Representations of extraspecial groups

Let `G` be an extraspecial group for the prime `p` (`TauCeti.IsExtraspecial p G`), so that its
centre `Z(G)` has order `p` and contains every commutator. This file treats the representations of
`G` on which the centre acts by scalars, through a nontrivial character; they are governed by the
scalar by which one central element acts. Fix a central element `z` and a scalar `ζ ≠ 1` of a field
`k`, and consider the representations of `G` over `k` on which `z` acts as multiplication by `ζ`.
On a nonzero such representation `z ≠ 1`, so `z` generates the centre, `ζ` is a `p`-th root of
unity other than `1`, and the whole centre acts through the character with value `ζ` at `z`. Then:

* the character of such a representation vanishes outside the centre;
* for finite `G` and `k` of characteristic zero, any two irreducible such representations are
  equivalent, and an irreducible one is equivalent to its twist by every automorphism of `G` that
  fixes `z`;
* for finite `G` and `k` algebraically closed of characteristic zero, an irreducible such
  representation has dimension `d` with `d² = [G : Z(G)]`, and every finite-dimensional such
  representation has dimension `d` times the dimension of its space of intertwiners from the
  irreducible one.

The equivalences with the twists are implementing operators for the automorphisms. When moreover
every equivariant endomorphism of the representation is a scalar, as Schur's lemma gives for an
irreducible representation of a finite group over an algebraically closed field,
`TauCeti.exists_isProjectiveRep_of_nonempty_equiv` assembles such operators into a projective
representation of a group of automorphisms; irreducibility over a field of characteristic zero
alone does not make the equivariant endomorphisms scalars. For an extraspecial `2`-group the
scalar is `ζ = -1` and `z` is the central involution. This is how automorphisms of the extraspecial
group `2^{1+24}` are made to act, up to scalars, on its representation of degree `4096` in Conway's
construction of the Monster.

All statements are the fully ramified theorem for the centre of `G`, from the module
`TauCeti.RepresentationTheory.Character.FullyRamified`: a nontrivial character of the centre is
fully ramified (`TauCeti.IsExtraspecial.isFullyRamified`), because a noncentral element has a
nontrivial commutator, which generates the centre. No irreducible such representation is
constructed here; for finite `G` and a character of the centre, which conjugation leaves invariant,
one exists by `Representation.exists_subrepresentation_isIrreducible_forall_apply_eq_smul`.

## Main results

In the following, `z` is a central element acting by a scalar `ζ ≠ 1`.

* `TauCeti.IsExtraspecial.isFullyRamified`: a nontrivial character of the centre of an
  extraspecial group is fully ramified.
* `TauCeti.IsExtraspecial.character_eq_zero_of_notMem_center`: the character of a representation
  on which `z` acts by `ζ` vanishes outside the centre.
* `TauCeti.IsExtraspecial.nonempty_equiv`: for finite `G` in characteristic zero, two irreducible
  representations on which `z` acts by `ζ` are equivalent.
* `TauCeti.IsExtraspecial.nonempty_equiv_comp`: for finite `G` in characteristic zero, an
  irreducible representation on which `z` acts by `ζ` is equivalent to its twist by an
  automorphism fixing `z`.
* `TauCeti.IsExtraspecial.finrank_sq_eq_index_center`: for finite `G` over an algebraically closed
  field of characteristic zero, the dimension `d` of an irreducible representation on which `z`
  acts by `ζ` satisfies `d² = [G : Z(G)]`.
* `TauCeti.IsExtraspecial.finrank_eq_finrank_mul_finrank_intertwiningMap`: under the same
  hypotheses, a finite-dimensional representation on which `z` acts by `ζ` has dimension `d` times
  that of its space of intertwiners from the irreducible one.

## References

* D. Gorenstein, *Finite Groups*, second edition, Chelsea, 1980, Chapter 5, §5.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6, for fully ramified characters.
* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540, for the use made of the uniqueness.
-/

public section

open Module Representation Subgroup
open scoped commutatorElement

namespace TauCeti.IsExtraspecial

variable {p : ℕ} {G k V W : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **Nontrivial central characters of an extraspecial group are fully ramified.** The centre of
an extraspecial group contains every commutator, and a noncentral element `g` has a nontrivial
commutator `g x g⁻¹ x⁻¹`; this commutator generates the centre, so a nontrivial character of the
centre is not `1` on it. -/
theorem isFullyRamified (h : IsExtraspecial p G) {θ : center G →* kˣ} (hθ : θ ≠ 1) :
    θ.IsFullyRamified where
  commutator_mem g x := by
    rw [← commutatorElement_def]
    exact h.commutatorElement_mem_center g x
  exists_ne_one g hg := by
    obtain ⟨x, hx⟩ : ∃ x : G, ⁅g, x⁆ ≠ 1 := by
      by_contra! hall
      exact hg (mem_center_iff.2 fun y ↦ (commutatorElement_eq_one_iff_mul_comm.1 (hall y)).symm)
    rw [commutatorElement_def] at hx
    have hmem : g * x * g⁻¹ * x⁻¹ ∈ center G := by
      rw [← commutatorElement_def]
      exact h.commutatorElement_mem_center g x
    exact ⟨x, fun h1 ↦ hθ (h.monoidHom_center_ext hmem hx (h1.trans (MonoidHom.one_apply _).symm))⟩

/-- If the central element `z ≠ 1` of an extraspecial group acts on a representation by the value
at `z` of a character `θ` of the centre, then the whole centre acts through `θ`. -/
private theorem apply_eq_smul (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G) (hz1 : z ≠ 1)
    {θ : center G →* kˣ} {ζ : k} (hθz : (θ ⟨z, hz⟩ : k) = ζ) (σ : Representation k G W)
    (hσ : ∀ ξ, σ z ξ = ζ • ξ) (c : center G) (ξ : W) : σ c ξ = (θ c : k) • ξ := by
  -- Both sides are homomorphisms on the centre, and they agree at `z`.
  have key : σ.comp (center G).subtype =
      (algebraMap k (Module.End k W)).toMonoidHom.comp ((Units.coeHom k).comp θ) :=
    h.monoidHom_center_ext hz hz1 (LinearMap.ext fun η ↦ by simpa [hθz] using hσ η)
  simpa using LinearMap.congr_fun (DFunLike.congr_fun key c) ξ

/-- If a central element `z` of an extraspecial group acts on a nonzero representation by a scalar
`ζ ≠ 1`, then `z ≠ 1`, and `ζ` is the value at `z` of a fully ramified character of the centre. -/
private theorem exists_isFullyRamified (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G)
    {ζ : k} (hζ : ζ ≠ 1) (ρ : Representation k G V) [Nontrivial V] (hρ : ∀ ξ, ρ z ξ = ζ • ξ) :
    ∃ θ : center G →* kˣ, θ.IsFullyRamified ∧ z ≠ 1 ∧ (θ ⟨z, hz⟩ : k) = ζ := by
  have := Fact.mk h.prime
  have := h.finite_center
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : V)
  have hz1 : z ≠ 1 := by
    rintro rfl
    exact hζ (smul_left_injective k hξ₀ (by simpa using (hρ ξ₀).symm))
  have hne : (⟨z, hz⟩ : center G) ≠ 1 := fun h1 ↦ hz1 (by simpa using h1)
  have hzp : (⟨z, hz⟩ : center G) ^ p = 1 := by
    rw [← h.natCard_center]
    exact pow_card_eq_one'
  have hzp' : z ^ p = 1 := by simpa using congrArg Subtype.val hzp
  -- The scalar `ζ` is a `p`-th root of unity, because `z ^ p = 1` acts by `ζ ^ p`.
  have hpow (n : ℕ) (ξ : V) : ρ (z ^ n) ξ = ζ ^ n • ξ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, hρ, smul_smul, pow_succ']
  have hζp : ζ ^ p = 1 :=
    smul_left_injective k hξ₀ (by simpa [hzp'] using (hpow p ξ₀).symm)
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hζp h.prime.ne_zero
  have hord : orderOf u ∣ orderOf (⟨z, hz⟩ : center G) := by
    rw [orderOf_eq_prime hzp hne]
    exact orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [hu] using hζp))
  -- The character of the centre, which `z` generates, taking the value `ζ` at `z`.
  let θ : center G →* kˣ :=
    monoidHomOfForallMemZpowers (fun _ ↦ mem_zpowers_of_prime_card h.natCard_center hne) hord
  have hθz : θ ⟨z, hz⟩ = u := monoidHomOfForallMemZpowers_apply_gen _ _
  refine ⟨θ, h.isFullyRamified fun h1 ↦ hζ ?_, hz1, by rw [hθz, hu]⟩
  rw [← hu, ← hθz, h1, MonoidHom.one_apply, Units.val_one]

/-- **Characters with a nontrivial central scalar vanish outside the centre.** In a representation
of an extraspecial group on which a central element `z` acts by a scalar `ζ ≠ 1`, the character
is `0` at every noncentral element. Neither the group nor the representation need be finite. -/
theorem character_eq_zero_of_notMem_center (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G)
    {ζ : k} (hζ : ζ ≠ 1) (ρ : Representation k G V) (hρ : ∀ ξ, ρ z ξ = ζ • ξ) {g : G}
    (hg : g ∉ center G) : ρ.character g = 0 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [character, Subsingleton.elim (ρ g) 0, map_zero]
  · obtain ⟨θ, hθ, hz1, hθz⟩ := h.exists_isFullyRamified hz hζ ρ hρ
    exact hθ.character_eq_zero_of_notMem ρ (h.apply_eq_smul hz hz1 hθz ρ hρ) hg

variable [Finite G]

/-- **Uniqueness of the irreducible representation with a given central scalar.** Over a field of
characteristic zero, two irreducible representations of a finite extraspecial group on which a
central element `z` acts by the same scalar `ζ ≠ 1` are equivalent. -/
theorem nonempty_equiv [CharZero k] (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G) {ζ : k}
    (hζ : ζ ≠ 1) (ρ : Representation k G V) [ρ.IsIrreducible] (σ : Representation k G W)
    [σ.IsIrreducible] (hρ : ∀ ξ, ρ z ξ = ζ • ξ) (hσ : ∀ ξ, σ z ξ = ζ • ξ) :
    Nonempty (ρ.Equiv σ) := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  obtain ⟨θ, hθ, hz1, hθz⟩ := h.exists_isFullyRamified hz hζ ρ hρ
  exact hθ.nonempty_equiv ρ σ (h.apply_eq_smul hz hz1 hθz ρ hρ) (h.apply_eq_smul hz hz1 hθz σ hσ)

/-- **Twists by automorphisms fixing the centre.** Over a field of characteristic zero, an
irreducible representation `ρ` of a finite extraspecial group on which a central element `z` acts
by a scalar `ζ ≠ 1` is equivalent to its twist `ρ ∘ α` by every automorphism `α` with
`α z = z`. -/
theorem nonempty_equiv_comp [CharZero k] (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G)
    {ζ : k} (hζ : ζ ≠ 1) (ρ : Representation k G V) [ρ.IsIrreducible] (hρ : ∀ ξ, ρ z ξ = ζ • ξ)
    (α : MulAut G) (hα : α z = z) : Nonempty (ρ.Equiv (ρ.comp α.toMonoidHom)) := by
  have : Representation.IsIrreducible (ρ.comp α.toMonoidHom) :=
    (α.isIrreducible_comp_equiv_iff ρ).mpr inferInstance
  exact h.nonempty_equiv hz hζ ρ _ hρ fun ξ ↦ by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hα] using hρ ξ

/-- **The degree of the irreducible representation.** Over an algebraically closed field of
characteristic zero, an irreducible representation of a finite extraspecial group `G` on which a
central element acts by a scalar `ζ ≠ 1` has dimension `d` with `d² = [G : Z(G)]`. -/
theorem finrank_sq_eq_index_center [IsAlgClosed k] [CharZero k] (h : IsExtraspecial p G) {z : G}
    (hz : z ∈ center G) {ζ : k} (hζ : ζ ≠ 1) (ρ : Representation k G V) [ρ.IsIrreducible]
    (hρ : ∀ ξ, ρ z ξ = ζ • ξ) : finrank k V ^ 2 = (center G).index := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  obtain ⟨θ, hθ, hz1, hθz⟩ := h.exists_isFullyRamified hz hζ ρ hρ
  exact hθ.finrank_sq_eq_index ρ (h.apply_eq_smul hz hz1 hθz ρ hρ)

/-- **Representations with a nontrivial central scalar are isotypic.** Over an algebraically
closed field of characteristic zero, let `ρ` be an irreducible and `σ` a finite-dimensional
representation of a finite extraspecial group, on both of which a central element `z` acts by the
same scalar `ζ ≠ 1`. Then `σ` has dimension `dim ρ · dim Hom(ρ, σ)`, the dimension of a sum of
copies of `ρ`. -/
theorem finrank_eq_finrank_mul_finrank_intertwiningMap [IsAlgClosed k] [CharZero k]
    (h : IsExtraspecial p G) {z : G} (hz : z ∈ center G) {ζ : k} (hζ : ζ ≠ 1)
    (ρ : Representation k G V) [ρ.IsIrreducible] (σ : Representation k G W)
    [FiniteDimensional k W] (hρ : ∀ ξ, ρ z ξ = ζ • ξ) (hσ : ∀ ξ, σ z ξ = ζ • ξ) :
    finrank k W = finrank k V * finrank k (IntertwiningMap ρ σ) := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  obtain ⟨θ, hθ, hz1, hθz⟩ := h.exists_isFullyRamified hz hζ ρ hρ
  exact hθ.finrank_eq_finrank_mul_finrank_intertwiningMap ρ σ (h.apply_eq_smul hz hz1 hθz ρ hρ)
    (h.apply_eq_smul hz hz1 hθz σ hσ)

end TauCeti.IsExtraspecial
