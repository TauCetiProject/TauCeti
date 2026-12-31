/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.LinearCharacter.TwistedAugmentation
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Smooth characters separate the vectors of a smooth representation

Let `k` be a separably closed field, and `N` a commutative topological group that is the union of a
directed family of subgroups with pro-orders invertible in `k`. The main example is the additive
group of a nonarchimedean local field, the union of its balls, for `k` of characteristic different
from the residue characteristic. For a smooth representation `V` of `N` and a character `χ` let
`V(χ)` be the span of the vectors `n v - χ(n) v`. Then a nonzero vector `v` of `V` lies outside
`V(χ)` for some smooth character `χ`, that is, it is nonzero in the largest quotient of `V` on which
`N` acts through `χ`.

For the proof, let `I` be the ideal of the elements of the group algebra `k[N]` that annihilate `v`.
Every element of `N` has a power that fixes `v`, with exponent invertible in `k`, so the quotient of
`k[N]` by a maximal ideal containing `I` is separable over `k`, hence equal to `k`. This gives a
character `χ` such that the extension `φ : k[N] → k` of `χ` vanishes on `I`. If `v` lay in `V(χ)`,
then a sum `∑ χ(n)⁻¹ n` over the cosets of an open subgroup in one of the given subgroups would lie
in `I`. But `φ` maps this sum to the index of the subgroup, which is nonzero in `k`.

## Main results

* `Representation.exists_isSmoothCharacter_notMem_coinvariantsKer`: the separation statement.
* `Representation.iInf_coinvariantsKer_charTwist_inv_eq_bot`: the intersection of the `V(χ)` over
  the smooth characters `χ` is zero.
* `Representation.isTrivial_of_forall_subsingleton_coinvariants`: if the largest quotient on which
  `N` acts through `χ` vanishes for every smooth `χ ≠ 1`, then `N` acts trivially.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §8.1.
-/

public section

open TauCeti

namespace Representation

variable {k N V ι : Type*} [Field k] [CommGroup N] [AddCommGroup V] [Module k V]

variable [TopologicalSpace N] [SeparatelyContinuousMul N] (ρ : Representation k N V) [IsSmooth ρ]

/-- Let `C` be a subgroup of pro-order invertible in `k`, and `χ` a smooth character whose extension
to `k[N]` vanishes on the annihilator of `v`. Then `v` does not lie in the span of the vectors
`ρ c w - χ c • w` with `c` in `C`. -/
private theorem notMem_coinvariantsKer_comp_subtype {χ : N →* kˣ} (hs : IsSmoothCharacter χ) {v : V}
    (hχ : ∀ r : MonoidAlgebra k N, ρ.asAlgebraHom r v = 0 →
      MonoidAlgebra.lift k k N ((Units.coeHom k).comp χ) r = 0) {C : Subgroup N}
    (hC : HasUnitProOrder k C) :
    v ∉ Coinvariants.ker ((charTwist χ⁻¹ ρ).comp C.subtype) := by
  -- Otherwise a relative norm of `v` for the twisted action would vanish, and this is the action on
  -- `v` of an element of `k[N]` that `χ` maps to an index.
  intro hv
  have := hs.inv.isSmooth_charTwist ρ
  obtain ⟨T, hT, h⟩ := exists_isOpen_forall_relNorm_eq_zero _ hv
  have hindex : (T.index : k) ≠ 0 :=
    (hC.isUnit_index_openNormalSubgroup ⟨⟨T, hT⟩, inferInstance⟩).ne_zero
  have : T.FiniteIndex := ⟨fun h ↦ hindex (by simp [h])⟩
  have := Fintype.ofFinite (C ⧸ T)
  have h0 := h T le_rfl
  rw [relNorm_apply] at h0
  have h1 := hχ (∑ q : C ⧸ T, MonoidAlgebra.single (q.out : N) (((χ q.out)⁻¹ : kˣ) : k))
    (by simpa using h0)
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hindex
  exact hindex (by simpa using h1)

variable {K : ι → Subgroup N} [IsSepClosed k]

/-- **Smooth characters separate vectors.** Let `N` be a commutative group that is the union of a
directed family of subgroups whose pro-orders are invertible in the separably closed field `k`. For
a nonzero vector `v` of a smooth representation of `N` there is a smooth character `χ` such that `v`
does not lie in the span of the vectors `ρ n w - χ n • w`. -/
theorem exists_isSmoothCharacter_notMem_coinvariantsKer (hK : Directed (· ≤ ·) K)
    (hN : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) {v : V} (hv : v ≠ 0) :
    ∃ χ : N →* kˣ, IsSmoothCharacter χ ∧ v ∉ Coinvariants.ker (charTwist χ⁻¹ ρ) := by
  have htop : Function.Surjective (⊤ : Subgroup N).subtype :=
    fun n ↦ ⟨⟨n, Subgroup.mem_top n⟩, rfl⟩
  have hpow (n : N) : ∃ j : ℕ, (j : k) ≠ 0 ∧ (ρ n ^ j) v = v := by
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have hn : n ∈ (⊤ : Subgroup N) := Subgroup.mem_top n
      rw [← hN, iSup_of_empty, Subgroup.mem_bot] at hn
      exact ⟨1, by simp, by simp [hn]⟩
    | inr _ =>
      obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hK).1 (hN ▸ Subgroup.mem_top n)
      let T := stabilizer (ρ.comp (K i).subtype) v
      refine ⟨T.index, ((hk i).isUnit_index_openNormalSubgroup
        ⟨⟨T, IsSmooth.isOpen_stabilizer v⟩, inferInstance⟩).ne_zero, ?_⟩
      simpa using mem_stabilizer.1 (T.pow_index_mem (⟨n, hi⟩ : K i))
  obtain ⟨χ, hχ⟩ := ρ.exists_character_lift_eq_zero_of_asAlgebraHom_apply_eq_zero hv hpow
  -- The character is trivial on the open stabilizer of `v`.
  have hs : IsSmoothCharacter χ := by
    refine isSmoothCharacter_iff.2 <| Subgroup.isOpen_mono (fun n hn ↦ ?_)
      (IsSmooth.isOpen_stabilizer (ρ := ρ) v)
    have h := hχ (MonoidAlgebra.of k N n - 1) (by simpa [sub_eq_zero] using hn)
    exact Units.ext (by simpa [sub_eq_zero] using h)
  refine ⟨χ, hs, fun h ↦ ?_⟩
  rw [← coinvariantsKer_comp_of_surjective _ _ htop] at h
  cases isEmpty_or_nonempty ι with
  | inl _ => exact hv (by simpa [coinvariantsKer_comp_subtype_eq_iSup _ hN.symm] using h)
  | inr _ =>
    obtain ⟨i, hi⟩ := (mem_coinvariantsKer_comp_subtype_iff_of_directed _ hK hN.symm).1 h
    exact ρ.notMem_coinvariantsKer_comp_subtype hs hχ (hk i) hi

/-- Let `N` be a commutative group that is the union of a directed family of subgroups whose
pro-orders are invertible in the separably closed field `k`. For a smooth representation of `N`, the
spans `V(χ)` of the vectors `ρ n v - χ n • v`, for `χ` running through the smooth characters, have
zero intersection. -/
theorem iInf_coinvariantsKer_charTwist_inv_eq_bot (hK : Directed (· ≤ ·) K)
    (hN : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) :
    ⨅ (χ : N →* kˣ) (_ : IsSmoothCharacter χ), Coinvariants.ker (charTwist χ⁻¹ ρ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ by_contra fun h0 ↦ ?_
  obtain ⟨χ, hχ, h⟩ := ρ.exists_isSmoothCharacter_notMem_coinvariantsKer hK hN hk h0
  exact h ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv χ) hχ)

/-- **A smooth representation of `N` with no nontrivial smooth character in its quotients is
trivial.** Let `N` be a commutative group that is the union of a directed family of subgroups whose
pro-orders are invertible in the separably closed field `k`. If for every smooth character `χ ≠ 1`
the largest quotient of `V` on which `N` acts through `χ` is zero, then `N` acts trivially on `V`. -/
theorem isTrivial_of_forall_subsingleton_coinvariants (hK : Directed (· ≤ ·) K)
    (hN : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i))
    (h : ∀ χ : N →* kˣ, IsSmoothCharacter χ → χ ≠ 1 →
      Subsingleton (Coinvariants (charTwist χ⁻¹ ρ))) : ρ.IsTrivial := by
  refine ⟨fun n ↦ LinearMap.ext fun v ↦ sub_eq_zero.1 <| by_contra fun h0 ↦ ?_⟩
  obtain ⟨χ, hχ, hv⟩ := ρ.exists_isSmoothCharacter_notMem_coinvariantsKer hK hN hk h0
  rcases eq_or_ne χ 1 with rfl | h1
  · exact hv (by simpa using apply_sub_smul_mem_coinvariantsKer_charTwist_inv (χ := 1) (ρ := ρ) n v)
  · have := h χ hχ h1
    exact hv ((Coinvariants.mk_eq_zero _).1 (Subsingleton.elim _ _))

end Representation
