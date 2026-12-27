/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character

/-!
# Comparing a spherical representation to a character on a subgroup

Let `G = B K`. A character `χ` of `B` trivial on `B ∩ K` gives a spherical vector in
the coinduction of `χ` from `B` to `G`, with value `χ b` at `b k`. We compare the Hecke
character of this coinduction with the action on the `K`-fixed space of `π`.

Take one `g` per double coset and representatives `bᵢ kᵢ` for the left cosets of `K` in
`K g K`. The test is that the fixed space is nonzero and that, for each such `g`,
`∑ i, π (bᵢ kᵢ) v = (∑ i, χ bᵢ) • v` for every `K`-fixed `v`.
The finite systems imply that `K` is commensurated by `G`.
For the normalized Satake test one takes `χ b = δ(b)^(1/2) t(ν(b))`.
-/

public section

namespace Representation

universe u v

variable {G : Type u} [Group G] {B K : Subgroup G} {A V : Type*}
  [CommSemiring A] [AddCommMonoid V] [Module A V]
  (σ : Representation A B A) (hBK : ∀ g : G, ∃ b ∈ B, ∃ k ∈ K, g = b * k)
  (hσ : ∀ b : B, (b : G) ∈ K → σ b = 1)

/-- The coinduction itself has the prescribed spherical character. -/
theorem hasSphericalCharacter_coind [Nontrivial A] :
    (σ.coind B.subtype).HasSphericalCharacter K (σ.coindHeckeCharacter hBK hσ) where
  nontrivial := (σ.coindSphericalEquiv hBK hσ).symm.injective.nontrivial
  heckeAction_apply := σ.heckeAction_coind_apply hBK hσ

/-- A representation `π` has the spherical character of the coinduction of `σ` iff its
`K`-fixed space is nonzero and, for each representative `γ j` of a double coset, the sum
of `π (bᵢ kᵢ)` over a system of representatives of `K (γ j) K / K` acts on that space by
the scalar `∑ i, σ bᵢ 1`. The finite systems imply that `K` is commensurated by `G`. -/
theorem hasSphericalCharacter_coindHeckeCharacter_iff
    {J : Type*} (γ : J → G) (hγ : ∀ g, ∃ j, g ∈ DoubleCoset.doubleCoset (γ j) K K)
    {ι : J → Type v} [∀ j, Fintype (ι j)] (b : ∀ j, ι j → B) (k : ∀ j, ι j → K)
    (hr : ∀ j, K.IsCosetSystem K (γ j) fun i ↦ (b j i).val * (k j i).val)
    (π : Representation A G V) :
    π.HasSphericalCharacter K (σ.coindHeckeCharacter hBK hσ) ↔
      Nontrivial (weightSpace (π.comp K.subtype) 1) ∧
        ∀ (j : J) (v : V), v ∈ weightSpace (π.comp K.subtype) 1 →
          ∑ i, π ((b j i).val * (k j i).val) v = (∑ i, σ (b j i) 1) • v := by
  rw [hasSphericalCharacter_iff_of_isCosetSystem K π _ γ hγ
    (r := fun j i ↦ (b j i).val * (k j i).val) hr]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun v ↦ ?_
  refine forall_congr' fun _ ↦ ?_
  have := (hr j).isFiniteRelIndex
  rw [coindHeckeCharacter_indicatorDoubleCoset_eq_finsum _ _ _ _ _ (hr j),
    finsum_eq_sum_of_fintype]

end Representation
