/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.PairAlg

/-!
# Maps of pairs out of `(S, T ^ n)` and the basis points of `B_{S, T ^ n}`

For a test `S` and lifts `b_i ∈ B_S` of elements of `T`, the *basis points*
`(b_i, (θ(b_i), e_i))` of `B_{S, T ^ n}` (`TauCeti.PadicTest.HodgeTatePair.basisPoint`) pin down
maps of pairs out of `(S, T ^ n)`: for a map of tests `f` and points `χ_i` of `B_{S', M'}` over
the images of the `θ(b_i)`, exactly one map of pairs over `f` sends each basis point to `χ_i`
(`TauCeti.PadicTest.HodgeTatePair.existsUnique_hom_pairRingMap_basisPoint`). The difference
`χ_i - f(b_i)` lies in the kernel of `B_{S'} → T'`, so it is `ι(t_i)` for exactly one `t_i`, and
the map sends `e_i` to `(t_i, m_i)`, with `m_i` the `M'` component of `χ_i`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: the step `h_existsUnique_hom_of_lift` in
  `New.Variety.IsChartCovered.pairRestrictBijective`.
-/

public section

noncomputable section

universe u

open CategoryTheory TrivSqZeroExt WittVector

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The basis vector `e_i` of `ULift (Fin n) → T` corresponds to the basis vector `e_i` of
`T ^ n`. -/
theorem freeModuleULiftEquiv_single (P : HodgeTatePair p R) (i : Fin P.rank) :
    P.freeModuleULiftEquiv (Pi.single (ULift.up i) 1) = Pi.single i 1 := by
  ext j
  rw [freeModuleULiftEquiv_apply]
  by_cases h : j = i
  · subst h
    simp
  · rw [Pi.single_eq_of_ne (fun h' ↦ h (congrArg ULift.down h')), Pi.single_eq_of_ne h]

/-- The *basis point* `(b, (θ(b), e_i))` of `B_{S, T ^ n}`, for `b ∈ B_S`. -/
@[expose]
def basisPoint (c : PadicTest p R) {n : ℕ} (b : c.Thickening) (i : Fin n) :
    (⟨c, n⟩ : HodgeTatePair p R).pairRing :=
  ⟨(b, inl (c.thickeningProj b) + inr (Pi.single (ULift.up i) 1)), by
    rw [mem_pairRing]
    simp⟩

/-- The `B_S` component of `basisPoint c b i` is `b`. -/
@[simp]
theorem basisPoint_val_fst (c : PadicTest p R) {n : ℕ} (b : c.Thickening) (i : Fin n) :
    (basisPoint c b i).val.1 = b :=
  (rfl)

/-- The `T ⊕ M` component of `basisPoint c b i` is `(θ(b), e_i)`. -/
@[simp]
theorem basisPoint_val_snd (c : PadicTest p R) {n : ℕ} (b : c.Thickening) (i : Fin n) :
    (basisPoint c b i).val.2 = inl (c.thickeningProj b) + inr (Pi.single (ULift.up i) 1) :=
  (rfl)

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))

/-- **Maps out of `(S, T ^ n)` on basis points.** Let `b_i ∈ B_S`, let `f : S ⟶ S'` be a map of
tests and let `χ_i ∈ B_{S', M'}` lie over `f(θ(b_i))`. Exactly one map of pairs
`g : (S, T ^ n) ⟶ (S', M')` over `f` sends each basis point `(b_i, (θ(b_i), e_i))` to `χ_i`. -/
theorem existsUnique_hom_pairRingMap_basisPoint {c : PadicTest p R} {n : ℕ}
    {D : HodgeTatePair p R} (f : c ⟶ D.test) (b : Fin n → c.Thickening) (χ : Fin n → D.pairRing)
    (hχ : ∀ i, D.pairRingToGeneric (χ i) = genericRingMap (c := c) f (c.thickeningProj (b i))) :
    ∃! g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D,
      g.testHom = f ∧ ∀ i, pairRingMap hker hτ g (basisPoint c (b i) i) = χ i := by
  -- `χ_i - f(b_i)` lies in the kernel of `B_{S'} → T'`, hence is `ι(t_i)`.
  have hmem (i : Fin n) :
      ∃ t, D.test.thickeningι hker hτ t = (χ i).val.1 - thickeningMap f (b i) := by
    refine (D.test.exact_thickeningι_thickeningProj hker hτ _).1 ?_
    rw [map_sub, thickeningProj_thickeningMap, ← pairRingToGeneric_apply, hχ, sub_self]
  choose t ht using hmem
  refine (existsUnique_congr fun g ↦ and_congr_right fun hg ↦ forall_congr' fun i ↦ ?_).1
    (existsUnique_hom (P := ⟨c, n⟩) (Q := D) f
      fun i ↦ (t i, D.freeModuleULiftEquiv (χ i).val.2.snd))
  subst hg
  dsimp only
  refine Iff.symm ?_
  have hχ' : (χ i).val.2.fst = genericRingMap (c := c) g.testHom (c.thickeningProj (b i)) := by
    rw [← thickeningProj_pairRing, ← pairRingToGeneric_apply, hχ]
  rw [Subtype.ext_iff, Prod.ext_iff, TrivSqZeroExt.ext_iff, pairRingMap_apply_val_fst,
    pairRingMap_apply_val_snd, sqZeroMap_apply,
    basisPoint_val_fst, basisPoint_val_snd]
  simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add,
    hχ', true_and]
  rw [freeModuleULiftEquiv_single (⟨c, n⟩ : HodgeTatePair p R) i, ← eq_sub_iff_add_eq', ← ht,
    (D.test.thickeningι_injective hker hτ).eq_iff, LinearEquiv.symm_apply_eq, Prod.ext_iff]

end TauCeti.PadicTest.HodgeTatePair
