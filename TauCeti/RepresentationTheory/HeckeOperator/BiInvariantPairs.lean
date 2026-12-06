/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Pullback

import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Function

/-!
# One-sided sections and Hecke stability of bi-invariant function pairs

Algebraic and representation-theoretic core of Hecke-stable matching pairs at split matched places:

* `TauCeti.exists_subset_one_side_of_involutive`: chooses a one-sided section `V` above a set `S`
  of points moved by an involution `conj`.
* `TauCeti.indicator_inf_eq_indicator_mul`: expresses `(M ⊓ L).indicator 1` and its pullback along
  `bc` in terms of `M.indicator 1` and `L.indicator 1`.
* `Representation.heckeOperator_comp_of_inv_mul_mem`: identifies pulled-back and local Hecke
  operators when `bc (a h)` and `a' (φ h)` differ by an element fixing `v`.
* `Representation.heckeOperator_indicator_mul_of_mem`, `heckeOperator_right_invariant`, and
  `heckeOperator_comp_leftTranslation`: commutation with `1_L`, preservation of right invariance,
  and intertwining with `F ↦ F ∘ bc`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` (`New.exists_places_above_one_side`,
`New.heckeSplit_comp_baseChangeGf`, `New.isHeckeStableAt_biInvariantPairs`, and
`New.exists_isHeckeStableMatching`).
-/

public section

open Function Set

/-- Given a surjection `f : α → β`, an involution `conj : β → β`, and a set `S : Set β` disjoint
from the fixed points of `conj`, there exists `V : Set α` choosing exactly one preimage above each
conjugate pair `{w, conj w}` (`w ∈ S`). -/
theorem TauCeti.exists_subset_one_side_of_involutive {α β : Type*} {f : α → β}
    (hf : Surjective f) {conj : β → β} (hconj : Involutive conj) {S : Set β}
    (hS : ∀ w ∈ S, conj w ≠ w) :
    ∃ V : Set α, (∀ u ∈ V, f u ∈ S) ∧ InjOn f V ∧
      (∀ w ∈ f '' V, conj w ∉ f '' V) ∧ S ∪ conj '' S = f '' V ∪ conj '' (f '' V) := by
  let pair : α → Sym2 β := fun u ↦ s(f u, conj (f u))
  obtain ⟨V, hV, hbij⟩ := exists_subset_bijOn (f ⁻¹' S) pair
  have hcover : ∀ w ∈ S, ∃ v ∈ V, f v = w ∨ f v = conj w := fun w hw ↦ by
    obtain ⟨u, rfl⟩ := hf w
    obtain ⟨v, hv, hp⟩ := hbij.surjOn (mem_image_of_mem pair hw)
    rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨v, hv, .inl h1⟩
    · exact ⟨v, hv, .inr h1⟩
  have hinj : InjOn f V := InjOn.of_comp (g := fun w : β ↦ s(w, conj w)) hbij.injOn
  refine ⟨V, fun _ hu ↦ hV hu, hinj, ?_, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have hp : pair v = pair u := by simp only [pair, hvu, hconj (f u), Sym2.eq_swap]
    exact hS (f u) (hV hu) (hvu.symm.trans (congrArg f (hbij.injOn hv hu hp)))
  · rintro w (hw | ⟨w', hw', rfl⟩)
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w hw
      · exact .inl ⟨v, hv, h1⟩
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, by rw [h2, hconj]⟩
    · obtain ⟨v, hv, h1 | h2⟩ := hcover w' hw'
      · exact .inr ⟨f v, ⟨v, hv, rfl⟩, h1 ▸ rfl⟩
      · exact .inl ⟨v, hv, h2⟩
  · rintro w (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · exact .inl (hV hv)
    · exact .inr ⟨f v, hV hv, rfl⟩

/-- If `bc g ∈ M → bc g ∈ L` for all `g : G`, then `((M ⊓ L : Subgroup G') : Set G').indicator 1`
equals `(L : Set G').indicator 1 * (M : Set G').indicator 1` and its pullback along `bc` equals
`(M : Set G').indicator 1 ∘ bc`. -/
theorem TauCeti.indicator_inf_eq_indicator_mul {A G G' : Type*} [Semiring A] [Group G] [Group G']
    (bc : G →* G') (M L : Subgroup G') (hML : ∀ g : G, bc g ∈ M → bc g ∈ L) :
    ((M ⊓ L : Subgroup G') : Set G').indicator (1 : G' → A) ∘ bc =
        (M : Set G').indicator (1 : G' → A) ∘ bc ∧
      ((M ⊓ L : Subgroup G') : Set G').indicator (1 : G' → A) =
        (L : Set G').indicator (1 : G' → A) * (M : Set G').indicator (1 : G' → A) := by
  classical
  constructor
  · ext g
    by_cases hg : bc g ∈ M
    · simp only [comp_apply, indicator, SetLike.mem_coe, Subgroup.mem_inf, hg, hML g hg,
        and_self, ↓reduceIte]
    · simp only [comp_apply, indicator, SetLike.mem_coe, Subgroup.mem_inf, hg, false_and,
        ↓reduceIte]
  · ext g
    by_cases hL : g ∈ L <;> by_cases hM : g ∈ M <;>
      simp only [Pi.mul_apply, indicator, SetLike.mem_coe, Subgroup.mem_inf, Pi.one_apply, hL, hM,
        and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]

namespace Representation

variable {A G G' H H' W : Type*} [CommSemiring A] [Group G] [Group G'] [Group H] [Group H']
  [AddCommMonoid W] [Module A W]

/-- If `bc (a h)` and `a' (φ h)` differ by an element of a subgroup `N` fixing `v`, and `φ` meets
every left coset of `K'`, then the Hecke operator of `f ∘ φ` at `K'.comap φ` agrees on `v` with
the Hecke operator of `f` at `K'`. -/
theorem heckeOperator_comp_of_inv_mul_mem (π : Representation A G' W) (bc : G →* G')
    (a : H →* G) (a' : H' →* G') (φ : H →* H') {K' : Subgroup H'} {N : Subgroup G'}
    {f : H' → A} {v : W} (hφ : Surjective fun h : H ↦ (φ h : H' ⧸ K'))
    (hf : ∀ g, ∀ k ∈ K', f (g * k) = f g) (hvK : v ∈ weightSpace ((π.comp a').comp K'.subtype) 1)
    (hvN : ∀ n ∈ N, π n v = v) (hdiff : ∀ h : H, (a' (φ h))⁻¹ * bc (a h) ∈ N) :
    heckeOperator ((π.comp bc).comp a) (K'.comap φ) (f ∘ φ) v =
      heckeOperator (π.comp a') K' f v := by
  have hact (h : H) : ((π.comp bc).comp a) h v = ((π.comp a').comp φ) h v := by
    have hmul : a' (φ h) * ((a' (φ h))⁻¹ * bc (a h)) = bc (a h) := mul_inv_cancel_left _ _
    simp only [MonoidHom.comp_apply]
    rw [← hmul, map_mul, mul_apply_eq_comp, hvN _ (hdiff h)]
  have heq : heckeOperator ((π.comp bc).comp a) (K'.comap φ) (f ∘ φ) v =
      heckeOperator ((π.comp a').comp φ) (K'.comap φ) (f ∘ φ) v := by
    apply heckeOperator_apply_eq_map_of_equiv (_root_.Equiv.refl (H ⧸ K'.comap φ)) LinearMap.id
    · intro _; rfl
    · intro q; exact hact q.out
  exact heq.trans (heckeOperator_comp_apply φ hφ hf hvK)

/-- A left-translation Hecke operator along `a' : H' →* G'` commutes with multiplication by
`(L : Set G').indicator 1` whenever `a'` lands in `L`. -/
theorem heckeOperator_indicator_mul_of_mem (ρ : Representation A H' (G' → A)) (a' : H' →* G')
    (hρ : ∀ h F g, ρ h F g = F ((a' h)⁻¹ * g)) {K' : Subgroup H'} {f : H' → A}
    (hf_fin : (support fun q : H' ⧸ K' ↦ f q.out).Finite) (L : Subgroup G')
    (ha' : ∀ h : H', a' h ∈ L) (F : G' → A) :
    ρ.heckeOperator K' f ((L : Set G').indicator (1 : G' → A) * F) =
      (L : Set G').indicator (1 : G' → A) * ρ.heckeOperator K' f F := by
  classical
  let μL : (G' → A) →ₗ[A] (G' → A) := LinearMap.mulLeft A ((L : Set G').indicator (1 : G' → A))
  symm
  refine heckeOperator_apply_map hf_fin μL (fun h _ x ↦ ?_) F
  ext g
  simp only [μL, LinearMap.mulLeft_apply, Pi.mul_apply, hρ, indicator, SetLike.mem_coe,
    Pi.one_apply, L.mul_mem_cancel_left (L.inv_mem (ha' h))]

/-- A left-translation Hecke operator preserves right invariance under any subgroup `M ≤ G'`. -/
theorem heckeOperator_right_invariant (ρ : Representation A H' (G' → A)) (a' : H' →* G')
    (hρ : ∀ h F g, ρ h F g = F ((a' h)⁻¹ * g)) {K' : Subgroup H'} {f : H' → A}
    (hf_fin : (support fun q : H' ⧸ K' ↦ f q.out).Finite) {F : G' → A} {m : G'}
    (hF : ∀ g : G', F (g * m) = F g) (g : G') :
    ρ.heckeOperator K' f F (g * m) = ρ.heckeOperator K' f F g := by
  let R : (G' → A) →ₗ[A] (G' → A) :=
    { toFun := fun φ x ↦ φ (x * m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomm : R (ρ.heckeOperator K' f F) = ρ.heckeOperator K' f (R F) :=
    heckeOperator_apply_map hf_fin R (fun h _ x ↦ by ext y; simp only [R, LinearMap.coe_mk,
      AddHom.coe_mk, hρ, mul_assoc]) F
  have hRF : R F = F := funext hF
  exact congrFun (hcomm.trans (congrArg _ hRF)) g

/-- Pulling back a left-translation Hecke operator along `bc : G →* G'` agrees with the local
Hecke operator on `G` when `bc (a h)` and `a' (φ h)` differ by an element fixing `F`. -/
theorem heckeOperator_comp_leftTranslation (π : Representation A G' (G' → A))
    (πG : Representation A G (G → A)) (bc : G →* G') (a : H →* G) (a' : H' →* G') (φ : H →* H')
    (hπ : ∀ g' F x, π g' F x = F (g'⁻¹ * x)) (hπG : ∀ g F x, πG g F x = F (g⁻¹ * x))
    {K' : Subgroup H'} {N : Subgroup G'} {f : H' → A}
    (hf_fin : (support fun q : H ⧸ K'.comap φ ↦ (f ∘ φ) q.out).Finite)
    (hφ : Surjective fun h : H ↦ (φ h : H' ⧸ K')) (hf : ∀ g, ∀ k ∈ K', f (g * k) = f g)
    {F : G' → A} (hFK : F ∈ weightSpace ((π.comp a').comp K'.subtype) 1)
    (hFN : ∀ n ∈ N, π n F = F) (hdiff : ∀ h : H, (a' (φ h))⁻¹ * bc (a h) ∈ N) :
    heckeOperator (πG.comp a) (K'.comap φ) (f ∘ φ) (F ∘ bc) =
      (heckeOperator (π.comp a') K' f F) ∘ bc := by
  let P : (G' → A) →ₗ[A] (G → A) :=
    { toFun := fun φ ↦ φ ∘ bc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hP : P (heckeOperator ((π.comp bc).comp a) (K'.comap φ) (f ∘ φ) F) =
      heckeOperator (πG.comp a) (K'.comap φ) (f ∘ φ) (P F) :=
    heckeOperator_apply_map hf_fin P (fun h _ x ↦ by
      ext g
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply, Function.comp_apply,
        hπ, hπG, map_mul, map_inv]) F
  exact hP.symm.trans
    (congrArg P (heckeOperator_comp_of_inv_mul_mem π bc a a' φ hφ hf hFK hFN hdiff))

end Representation
