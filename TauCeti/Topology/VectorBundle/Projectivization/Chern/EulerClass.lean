/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass

/-!
# The top Chern class is the Euler class

Let `E` be a complex vector bundle of rank `r + 1` with fibre inner products over a compact base
`B`. Its top Chern class `c_{r+1}(E) = TauCeti.chernClass F E V (r + 1)`, the last coefficient of
the projective relation

`a^{r+1} - π^* c₁(E) aʳ + ⋯ + (-1)^{r+1} π^* c_{r+1}(E) = 0`

of the line class `a` of `P(E)`, is the Euler class `e(E_ℝ) = TauCeti.complexEulerClass F E` of the
underlying real bundle with its canonical complex orientation
(`TauCeti.chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass`):

`c_{r+1}(E) = e(E_ℝ)`,

the Euler class being read with coefficients in `𝟙_ (ModuleCat ℤ)` through
`TopCat.uliftIntegralCohomologyEquiv`. In particular the top Chern class vanishes when `E` has a
nowhere-zero continuous section (`TauCeti.chernClass_eq_zero_of_forall_ne_zero`).

For a line, the class `c₁(E)` of the projective relation is the first Chern class of the determinant
line (`TauCeti.chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass`), which for a line is
the Euler class of `E_ℝ`. In rank at least `2`, by the splitting principle
(`TauCeti.exists_isOrthogonalLineSplitting_complex`) there is a map `f : X → B` of compact spaces,
injective on integral cohomology, such that `f^* E` has a line subbundle `L`. Then
`f^* E ≃ L ⊕ Lᗮ`. By the Whitney sum formula the top Chern class of `L ⊕ Lᗮ` is
`c₁(L) c_r(Lᗮ)`, the other terms vanishing above the ranks, and by the Whitney product formula
(`TauCeti.complexEulerClass_hermitianSum`) its Euler class is `e(L) e(Lᗮ)`. By naturality and
induction on the rank the two classes of `f^* E`, hence of `E`, agree.

## Main results

* `TauCeti.chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass`: the top Chern class is
  the Euler class of the underlying real bundle, `c_{r+1}(E) = e(E_ℝ)`.
* `TauCeti.chernClass_eq_zero_of_forall_ne_zero`: a nowhere-zero continuous section kills the top
  Chern class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14, Property 14.4 (the top Chern class is the Euler class of the underlying
  real bundle).
* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the Chern classes from the projective relation and the splitting principle).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum

namespace TauCeti

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology `i ↦ H²ⁱ(X; ℤ)`, graded by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-- For a line bundle the class `c₁(E)` of the projective relation is the Euler class of the
underlying real plane bundle: both are the first Chern class of the determinant line. -/
private theorem chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass
    (hF : finrank ℂ F = 0 + 1) :
    chernClass F E V (0 + 1) =
      (TopCat.of B).uliftIntegralCohomologyEquiv (2 * 0 + 2) (complexEulerClass F E hF) := by
  rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    firstChernClass_eq_lineFirstChernClass hF, lineFirstChernClass_def]

omit [CompactSpace B] in
/-- The top Chern class and the Euler class agree after pulling back along a map that splits off a
line subbundle `L` of the pullback, provided they agree on bundles of rank one less than that of
`E`: `f^* E ≃ L ⊕ Lᗮ`, the top Chern class of `L ⊕ Lᗮ` is `c₁(L) c_{m+1}(Lᗮ)` by the Whitney sum
formula, and its Euler class is `e(L) e(Lᗮ)` by the Whitney product formula. -/
private theorem chernClass_pullback_eq_of_hasLocalSubbundleFrames {X : Type}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, B)) {m : ℕ} (hn : finrank ℂ F = m + 1 + 1)
    {L : Π x, Submodule ℂ (((f : X → B) *ᵖ E) x)} (hL : HasLocalSubbundleFrames F (Fin 1) L)
    (ih : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℂ F] [FiniteDimensional ℂ F] {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace ℂ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
      [VectorBundle ℂ F E] [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [Fact (finrank ℂ V = finrank ℂ F)] (hF : finrank ℂ F = m + 1),
        chernClass F E V (m + 1) =
          (TopCat.of B).uliftIntegralCohomologyEquiv (2 * m + 2) (complexEulerClass F E hF)) :
    chernClass F ((f : X → B) *ᵖ E) V (m + 1 + 1) =
      (TopCat.of X).uliftIntegralCohomologyEquiv (2 * (m + 1) + 2)
        (complexEulerClass F ((f : X → B) *ᵖ E) hn) := by
  -- The line `L` and its orthogonal complement, of rank `m + 1`, as vector bundles.
  let := subbundleTopology F (F' := Fin 1 → ℂ) L
  let := hL.fiberBundle
  have := hL.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℂ) L
  have hLc : HasLocalSubbundleFrames F (Fin (m + 1)) fun x ↦ (L x)ᗮ := by
    simpa [hn] using hL.orthogonal
  let := subbundleTopology F (F' := Fin (m + 1) → ℂ) fun x ↦ (L x)ᗮ
  let := hLc.fiberBundle
  have := hLc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin (m + 1) → ℂ) fun x ↦ (L x)ᗮ
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 1)) = finrank ℂ (Fin 1 → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = finrank ℂ (Fin (m + 1) → ℂ)) :=
    ⟨by simp⟩
  have : Fact (finrank ℂ V = finrank ℂ ((Fin 1 → ℂ) × (Fin (m + 1) → ℂ))) :=
    ⟨by simp [(Fact.out : finrank ℂ V = finrank ℂ F), hn, add_comm]⟩
  have h₁ : finrank ℂ (Fin 1 → ℂ) = 0 + 1 := by simp
  have h₂ : finrank ℂ (Fin (m + 1) → ℂ) = m + 1 := by simp
  have h : finrank ℂ ((Fin 1 → ℂ) × (Fin (m + 1) → ℂ)) = m + 1 + 1 := by simp [add_comm]
  -- `f^* E` is isomorphic to `L ⊕ Lᗮ`.
  have (x : X) : FiniteDimensional ℂ (((f : X → B) *ᵖ E) x) :=
    VectorBundle.finiteDimensional ℂ F E (f x)
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (L x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ) L).continuous
    (isEmbedding_totalSpace_subbundle F (Fin (m + 1) → ℂ) fun x ↦ (L x)ᗮ).continuous
  rw [← chernClass_eq_of_continuousLinearEquiv (V' := V) hΦ,
    ← complexEulerClass_eq_of_fiberwise hn h hΦ, complexEulerClass_hermitianSum h₁ h₂ h,
    TopCat.uliftIntegralCohomologyEquiv_singularCup]
  -- In the even cohomology ring the Whitney sum formula leaves one term, `c₁(L) c_{m+1}(Lᗮ)`.
  apply DirectSum.of_injective (β := evenH(TopCat.of X)) (m + 1 + 1)
  refine (of_chernClass_hermitianSum (V₁ := EuclideanSpace ℂ (Fin 1))
      (V₂ := EuclideanSpace ℂ (Fin (m + 1))) (m + 1 + 1)).trans (Eq.trans ?_
    (TopCat.of_singularCup_evenSingularCohomology (X := TopCat.of X) (i := 1) (j := m + 1)
      (n := m + 1 + 1) (by omega) _ _).symm)
  rw [← chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass
      (V := EuclideanSpace ℂ (Fin 1)), ← ih (V := EuclideanSpace ℂ (Fin (m + 1))) h₂,
    Finset.sum_eq_single 1, Nat.add_sub_cancel]
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with hi | hi
    · obtain rfl : i = 0 := by omega
      rw [chernClass_eq_zero_of_finrank_lt (F := Fin (m + 1) → ℂ) (by simp), map_zero, mul_zero]
    · rw [chernClass_eq_zero_of_finrank_lt (F := Fin 1 → ℂ) (by simpa using hi), map_zero,
        zero_mul]
  · intro h1
    exact absurd (Finset.mem_range.2 (by omega)) h1

/-- **The top Chern class is the Euler class.** For a complex vector bundle `E` of rank `r + 1`
with fibre inner products over a compact base, the top Chern class `c_{r+1}(E)` of the projective
relation is the Euler class `e(E_ℝ)` of the underlying real bundle with its canonical complex
orientation (`TauCeti.complexEulerClass`), read with coefficients in `𝟙_ (ModuleCat ℤ)`. -/
theorem chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass {r : ℕ}
    (hF : finrank ℂ F = r + 1) :
    chernClass F E V (r + 1) =
      (TopCat.of B).uliftIntegralCohomologyEquiv (2 * r + 2) (complexEulerClass F E hF) := by
  induction r generalizing B F E V with
  | zero => exact chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass hF
  | succ m ih =>
  -- Pull back along a map `f`, injective on integral cohomology, after which `E` splits off a
  -- line; the classes of `f^* E` agree by induction on the rank.
  obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_complex E hF
  refine (TopCat.singularCohomologyInjective_iff _).1 hf (2 * (m + 1 + 1)) ?_
  rw [← chernClass_pullback]
  refine (chernClass_pullback_eq_of_hasLocalSubbundleFrames f hF (hL.hasLocalSubbundleFrames 0)
    fun hF ↦ ih hF).trans ?_
  rw [complexEulerClass_pullback]
  exact TopCat.uliftIntegralCohomologyEquiv_naturality _ (TopCat.ofHom f) _ _

/-- **A nowhere-zero section kills the top Chern class.** If a complex vector bundle `E` of rank
`r + 1` with fibre inner products over a compact base has a continuous section `s` with `s b ≠ 0`
for every `b`, then `c_{r+1}(E) = 0`. -/
theorem chernClass_eq_zero_of_forall_ne_zero {r : ℕ} (hF : finrank ℂ F = r + 1) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    chernClass F E V (r + 1) = 0 := by
  rw [chernClass_eq_uliftIntegralCohomologyEquiv_complexEulerClass hF,
    complexEulerClass_eq_zero_of_forall_ne_zero F E hF hs hs₀, map_zero]

end TauCeti
