/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Normal

/-!
# The Hall-primary image of corestriction

When a subgroup's order and index are coprime, the image of its positive-degree homology is
the part of the ambient homology killed by powers of the subgroup order. The proof of
`Subgroup.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero` uses annihilation
by the group order and the formula for corestriction after transfer (Löh, *Group Cohomology*,
Theorem 1.7.15).

For a normal subgroup `N` with coprime order and index, corestriction factors through the
coinvariants of the conjugation action of `G` on `Hₙ₊₁(N, A)`, and the induced map is injective
(`TauCeti.groupHomology.coresCoinvariants_injective`): the transfer of the corestriction of `z` is
the norm of `z` (`TauCeti.groupHomology.map_subtype_comp_transfer_eq_sum_conjNormalMap`), which is
the index times `z` in the coinvariants, while the order of `N` kills `Hₙ₊₁(N, A)`. Hence
`TauCeti.groupHomology.coresCoinvariantsEquivRange`: the coinvariants `Hₙ₊₁(N, A)_G` are the part
of `Hₙ₊₁(G, A)` killed by powers of the order of `N`, and
`TauCeti.groupHomology.coresCoinvariantsEquiv` identifies them with all of `Hₙ₊₁(G, A)` when
powers of the order of `N` kill every class. With trivial integral coefficients in degree
two, the Schur multiplier of a finite group has the coinvariants of the multiplier of a normal Hall
subgroup as its Hall-primary part (Löh, Theorem 1.7.15; Liu–Wood–Zureick-Brown, *A predicted
distribution for Galois groups of maximal unramified extensions*, Lemma 12.10).
-/

public section

universe u

open CategoryTheory TauCeti.groupHomology

namespace Subgroup

variable {R G : Type u} [CommRing R] [Group G]

/-- For a subgroup `S` whose order and index are coprime, a positive-degree homology class lies
in the image of corestriction from `S` if and only if a power of `Nat.card S` kills it.
The coefficients on `S` are obtained by restricting the ambient representation. -/
theorem mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero
    {A : Rep R G} (S : Subgroup G)
    (hS : Nat.Coprime (Nat.card S) S.index) {n : ℕ} {x : groupHomology A (n + 1)} :
    x ∈ LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype A)) (n + 1)).hom ↔
      ∃ j : ℕ, Nat.card S ^ j • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_nsmul]
    have hy : Nat.card S • y = 0 := by
      cases finite_or_infinite S with
      | inl h => exact _root_.groupHomology.natCard_nsmul_eq_zero y
      | inr h => simp only [Nat.card_eq_zero_of_infinite, zero_nsmul]
    rw [hy, map_zero]
  · rintro ⟨j, hj⟩
    -- Modulo the image, the subgroup index and the subgroup-order power both kill the class.
    let I := LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype A)) (n + 1)).hom
    have hi : S.index • x ∈ I := by
      by_cases h : S.index = 0
      · rw [h, zero_nsmul]
        exact I.zero_mem
      have : S.FiniteIndex := ⟨h⟩
      exact ⟨transfer A S (n + 1) x, transfer_comp_map_subtype_id_apply A S (n + 1) x⟩
    have hjq : Nat.card S ^ j • I.mkQ x = 0 := by
      rw [← map_nsmul, hj, map_zero]
    have hiq : S.index • I.mkQ x = 0 := by
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hi
    have hx : I.mkQ x = 0 := (nsmul_eq_zero_iff_of_coprime (hS.pow_left j)).mp ⟨hjq, hiq⟩
    exact (Submodule.Quotient.mk_eq_zero (p := I)).mp hx

end Subgroup

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {R G : Type u} [CommRing R] [Group G] (N : Subgroup G) [N.Normal] (A : Rep R G)

/-- **Corestriction from a normal Hall subgroup is injective on coinvariants**: when the order and
the index of the normal subgroup `N` are coprime, the map from the coinvariants of the
conjugation action of `G` on `Hₙ₊₁(N, A)` to `Hₙ₊₁(G, A)` induced by corestriction is
injective. -/
theorem coresCoinvariants_injective (hN : Nat.Coprime (Nat.card N) N.index) (n : ℕ) :
    Function.Injective (coresCoinvariants N A (n + 1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨z, rfl⟩ := Representation.Coinvariants.mk_surjective _ w
  rw [coresCoinvariants_mk] at hw
  refine (nsmul_eq_zero_iff_of_coprime hN).mp ⟨?_, ?_⟩
  · -- The order of `N` kills `Hₙ₊₁(N, A)`.
    rw [← map_nsmul]
    cases finite_or_infinite N with
    | inl _ => rw [_root_.groupHomology.natCard_nsmul_eq_zero, map_zero]
    | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_nsmul, map_zero]
  · -- The index kills the class of `z`: modulo the conjugation action, the norm of `z` is the
    -- index times `z`, and the norm is the transfer of the corestriction of `z`, which vanishes.
    by_cases h : N.index = 0
    · rw [h, zero_nsmul]
    have : N.FiniteIndex := ⟨h⟩
    let := N.fintypeQuotientOfFiniteIndex
    have hnorm := congrArg (fun f ↦ f.hom z) (map_subtype_comp_transfer_eq_sum_conjNormalMap N
      (fun q : G ⧸ N ↦ q.out) (fun q ↦ q.out_eq') A (n + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hw, map_zero, ModuleCat.hom_sum,
      LinearMap.sum_apply] at hnorm
    rw [← map_zero (Representation.Coinvariants.mk _), hnorm, map_sum]
    simp only [← conjNormalRepresentation_apply, Representation.Coinvariants.mk_self_apply,
      Finset.sum_const, Finset.card_univ, N.index_eq_card, Nat.card_eq_fintype_card]

/-- **The image of corestriction from a normal Hall subgroup is the coinvariants of its homology.**
When the order and the index of the normal subgroup `N` are coprime, corestriction identifies the
coinvariants of the conjugation action of `G` on `Hₙ₊₁(N, A)` with the image of corestriction in
`Hₙ₊₁(G, A)`, which consists of the classes killed by a power of `Nat.card N`
(`Subgroup.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero`). -/
noncomputable def coresCoinvariantsEquivRange (hN : Nat.Coprime (Nat.card N) N.index) (n : ℕ) :
    Representation.Coinvariants (conjNormalRepresentation N A (n + 1)) ≃ₗ[R]
      LinearMap.range (map N.subtype (𝟙 (Rep.res N.subtype A)) (n + 1)).hom :=
  (LinearEquiv.ofInjective _ (coresCoinvariants_injective N A hN n)).trans
    (LinearEquiv.ofEq _ _ (range_coresCoinvariants N A (n + 1)))

/-- `coresCoinvariantsEquivRange` sends the class of `z` to the corestriction of `z`. -/
@[simp]
theorem _root_.groupHomology.coe_coresCoinvariantsEquivRange_mk
    (hN : Nat.Coprime (Nat.card N) N.index) (n : ℕ)
    (z : groupHomology (Rep.res N.subtype A) (n + 1)) :
    (coresCoinvariantsEquivRange N A hN n (Representation.Coinvariants.mk _ z) :
        groupHomology A (n + 1)) =
      map N.subtype (𝟙 (Rep.res N.subtype A)) (n + 1) z :=
  coresCoinvariants_mk N A (n + 1) z

/-- **Corestriction from a normal Hall subgroup is bijective on coinvariants** when every class of
`Hₙ₊₁(G, A)` is killed by a power of the order of the normal subgroup `N`: then the image of
corestriction is everything
(`Subgroup.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero`). -/
theorem coresCoinvariants_bijective (hN : Nat.Coprime (Nat.card N) N.index) {n : ℕ}
    (h : ∀ x : groupHomology A (n + 1), ∃ j : ℕ, Nat.card N ^ j • x = 0) :
    Function.Bijective (coresCoinvariants N A (n + 1)) := by
  refine ⟨coresCoinvariants_injective N A hN n, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ :=
    (Subgroup.mem_range_groupHomology_map_subtype_iff_exists_pow_nsmul_eq_zero N hN).2 (h x)
  exact ⟨_, (coresCoinvariants_mk N A (n + 1) z).trans hz⟩

/-- **Corestriction identifies the coinvariants of a normal Hall subgroup with the homology** when
every class of `Hₙ₊₁(G, A)` is killed by a power of the order of the normal subgroup `N`: the
coinvariants of the conjugation action of `G` on `Hₙ₊₁(N, A)` are then all of `Hₙ₊₁(G, A)`. -/
noncomputable def coresCoinvariantsEquiv (hN : Nat.Coprime (Nat.card N) N.index) {n : ℕ}
    (h : ∀ x : groupHomology A (n + 1), ∃ j : ℕ, Nat.card N ^ j • x = 0) :
    Representation.Coinvariants (conjNormalRepresentation N A (n + 1)) ≃ₗ[R]
      groupHomology A (n + 1) :=
  LinearEquiv.ofBijective (coresCoinvariants N A (n + 1)) (coresCoinvariants_bijective N A hN h)

/-- `coresCoinvariantsEquiv` is `coresCoinvariants`. -/
@[simp]
theorem coe_coresCoinvariantsEquiv (hN : Nat.Coprime (Nat.card N) N.index) {n : ℕ}
    (h : ∀ x : groupHomology A (n + 1), ∃ j : ℕ, Nat.card N ^ j • x = 0) :
    ⇑(coresCoinvariantsEquiv N A hN h) = coresCoinvariants N A (n + 1) :=
  (rfl)

/-- The inverse Hall comparison takes an inclusion-induced class to its coinvariant class. -/
@[simp]
theorem _root_.groupHomology.coresCoinvariantsEquiv_symm_map
    (hN : Nat.Coprime (Nat.card N) N.index) {n : ℕ}
    (h : ∀ x : groupHomology A (n + 1), ∃ j : ℕ, Nat.card N ^ j • x = 0)
    (z : groupHomology (Rep.res N.subtype A) (n + 1)) :
    (coresCoinvariantsEquiv N A hN h).symm (map N.subtype (𝟙 (Rep.res N.subtype A)) (n + 1) z) =
      Representation.Coinvariants.mk _ z := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  rw [coe_coresCoinvariantsEquiv, coresCoinvariants_mk]

end TauCeti.groupHomology
