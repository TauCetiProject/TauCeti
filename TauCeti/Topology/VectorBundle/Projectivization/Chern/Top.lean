/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum
public import TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift

/-!
# Top Chern classes and integral Euler classes

The projective-relation Chern class is compared with the Euler class of the
canonically oriented underlying real bundle, retaining the native integral
coefficient equivalence and degree transport. Milnor and Stasheff,
*Characteristic Classes* (1974), §14, and Corollary 11.12.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

attribute [local instance 1100] ModuleCat.instLinear

/-- Finite-dimensional complex Hermitian model spaces are complete. -/
local instance (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

section Line

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fact (finrank ℂ V = finrank ℂ F)]

/-- In complex rank one the projective-relation class is the Euler class of the actual
underlying real plane with its canonical complex orientation, read in unit integral coefficients. -/
private theorem chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass
    (hF : finrank ℂ F = 1) :
    have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
    chernClass F E V 1 =
      (TopCat.of B).uliftIntegralCohomologyEquiv 2 (complexEulerClass F E (r := 0) hF) := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
    rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
  dsimp only
  rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass,
    firstChernClass_eq_lineFirstChernClass hF, lineFirstChernClass_def]

end Line

section TopWhitney

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
  [FiniteDimensional ℂ V₁] [Fact (finrank ℂ V₁ = finrank ℂ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
  [FiniteDimensional ℂ V₂] [Fact (finrank ℂ V₂ = finrank ℂ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ (F₁ × F₂))]

/-- Only the product of the two top classes survives in the top degree of the Whitney formula. -/
private theorem of_topChernClass_hermitianSum :
    of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) (finrank ℂ F₁ + finrank ℂ F₂)
        (chernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V (finrank ℂ F₁ + finrank ℂ F₂)) =
      of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) (finrank ℂ F₁)
          (chernClass F₁ E₁ V₁ (finrank ℂ F₁)) *
        of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) (finrank ℂ F₂)
          (chernClass F₂ E₂ V₂ (finrank ℂ F₂)) := by
  rw [of_chernClass_hermitianSum (V₁ := V₁) (V₂ := V₂)]
  have hzero (i : ℕ) (hi : i ≠ finrank ℂ F₁) :
      of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) i (chernClass F₁ E₁ V₁ i) *
        of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) (finrank ℂ F₁ + finrank ℂ F₂ - i)
          (chernClass F₂ E₂ V₂ (finrank ℂ F₁ + finrank ℂ F₂ - i)) = 0 := by
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [chernClass_eq_zero_of_finrank_lt (F := F₂) (E := E₂) (V := V₂) (by omega),
        map_zero, mul_zero]
    · rw [chernClass_eq_zero_of_finrank_lt (F := F₁) (E := E₁) (V := V₁) hi,
        map_zero, zero_mul]
  rw [Finset.sum_eq_single (finrank ℂ F₁)
    (fun i _ hi ↦ hzero i hi)
    (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))]
  apply congrArg ((of (fun i : ℕ ↦ (TopCat.of B).singularCohomology
    (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)) (finrank ℂ F₁)
      (chernClass F₁ E₁ V₁ (finrank ℂ F₁))) * ·)
  exact congrArg (fun i : ℕ ↦ of (fun j : ℕ ↦ (TopCat.of B).singularCohomology
    (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * j)) i (chernClass F₂ E₂ V₂ i))
    (by omega : finrank ℂ F₁ + finrank ℂ F₂ - finrank ℂ F₁ = finrank ℂ F₂)

/-- The top Whitney identity as the native cup product, with its exact degree equality. -/
private theorem topChernClass_hermitianSum {n₁ n₂ n : ℕ}
    (hF₁ : finrank ℂ F₁ = n₁) (hF₂ : finrank ℂ F₂ = n₂) (hn : n₁ + n₂ = n) :
    chernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V n =
      (TopCat.of B).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom (2 * n₁) (2 * n₂) (2 * n) (by omega)
        (chernClass F₁ E₁ V₁ n₁) (chernClass F₂ E₂ V₂ n₂) := by
  subst n₁; subst n₂; subst n
  apply DirectSum.of_injective (β := (fun i : ℕ ↦ (TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i))) (i := finrank ℂ F₁ + finrank ℂ F₂)
  rw [of_topChernClass_hermitianSum (V₁ := V₁) (V₂ := V₂),
    TopCat.of_singularCup_evenSingularCohomology]

end TopWhitney

section EulerWhitney

attribute [local instance 2000] MonoidalPreadditive.monoidalLinearInt
attribute [local instance 2000] Linear.preadditiveIntLinear

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  {r₁ r₂ r : ℕ}

/-- The orthogonal norm leaves the product bundle and its complex orientation unchanged. -/
private theorem complexEulerClass_hermitianSum (hF₁ : finrank ℂ F₁ = r₁ + 1)
    (hF₂ : finrank ℂ F₂ = r₂ + 1) (hF : finrank ℂ (F₁ × F₂) = r + 1) :
    have : FiniteDimensional ℂ F₁ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ F₂ := Module.finite_of_finrank_pos (by omega)
    complexEulerClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) hF =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (2 * r₁ + 2) (2 * r₂ + 2) (2 * r + 2)
        (by rw [finrank_prod, hF₁, hF₂] at hF; omega)
        (complexEulerClass F₁ E₁ hF₁) (complexEulerClass F₂ E₂ hF₂) := by
  have : FiniteDimensional ℂ F₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ F₂ := Module.finite_of_finrank_pos (by omega)
  let φ (x : B) : HermitianSum ℂ E₁ E₂ x ≃L[ℂ] (E₁ ×ᵇ E₂) x :=
    { HermitianSum.toProd x with
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  dsimp only
  rw [← complexEulerClass_prod hF₁ hF₂ hF]
  exact complexEulerClass_eq_of_fiberwise hF hF (φ := φ) continuous_id

end EulerWhitney

section LineWhitneyComparison

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℂ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℂ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
  [Fact (finrank ℂ V₂ = finrank ℂ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fact (finrank ℂ V = finrank ℂ (F₁ × F₂))]

/-- The two native Whitney products agree for a line and a complement whose comparison is known. -/
private theorem topChernClass_line_hermitianSum_eq {m : ℕ}
    (hF₁ : finrank ℂ F₁ = 1) (hF₂ : finrank ℂ F₂ = m + 1)
    (hP : finrank ℂ (F₁ × F₂) = m + 1 + 1)
    (ih :
      have : FiniteDimensional ℂ F₂ := Module.finite_of_finrank_pos (by omega)
      have : FiniteDimensional ℂ V₂ := Module.finite_of_finrank_pos (by
        rw [(Fact.out : finrank ℂ V₂ = finrank ℂ F₂), hF₂]; omega)
      chernClass F₂ E₂ V₂ (m + 1) =
      (by omega : 2 * m + 2 = 2 * (m + 1)) ▸
        (TopCat.of B).uliftIntegralCohomologyEquiv (2 * m + 2) (complexEulerClass F₂ E₂ hF₂)) :
    have : FiniteDimensional ℂ F₁ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ F₂ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V₂ := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V₂ = finrank ℂ F₂), hF₂]; omega)
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V = finrank ℂ (F₁ × F₂)), hP]; omega)
    chernClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) V (m + 1 + 1) =
      (by omega : 2 * (m + 1) + 2 = 2 * (m + 1 + 1)) ▸
        (TopCat.of B).uliftIntegralCohomologyEquiv (2 * (m + 1) + 2)
          (complexEulerClass (F₁ × F₂) (HermitianSum ℂ E₁ E₂) hP) := by
  have : FiniteDimensional ℂ F₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ F₂ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ V₂ := Module.finite_of_finrank_pos (by
    rw [(Fact.out : finrank ℂ V₂ = finrank ℂ F₂), hF₂]; omega)
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
    rw [(Fact.out : finrank ℂ V = finrank ℂ (F₁ × F₂)), hP]; omega)
  dsimp only at ih ⊢
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 1)) = finrank ℂ F₁) := ⟨by simp [hF₁]⟩
  have hC' := topChernClass_hermitianSum (F₁ := F₁) (F₂ := F₂) (E₁ := E₁) (E₂ := E₂)
    (V := V) (V₁ := EuclideanSpace ℂ (Fin 1)) (V₂ := V₂) hF₁ hF₂
    (by omega : 1 + (m + 1) = m + 1 + 1)
  rw [hC', complexEulerClass_hermitianSum (r₁ := 0) (r₂ := m) hF₁ hF₂ hP,
    TopCat.uliftIntegralCohomologyEquiv_singularCup,
    chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass hF₁, ih]
  rfl

end LineWhitneyComparison

section Comparison

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fact (finrank ℂ V = finrank ℂ F)]

omit [CompactSpace B] in
/-- After a pullback splits off a line, the top comparison reduces to the orthogonal complement. -/
private theorem topChern_pullback_eq_of_hasLocalSubbundleFrames {X : Type}
    [TopologicalSpace X] [CompactSpace X] (f : C(X, B)) {m : ℕ}
    (hF : finrank ℂ F = m + 1 + 1)
    {W : Π x, Submodule ℂ (((f : X → B) *ᵖ E) x)}
    (hW : HasLocalSubbundleFrames F (Fin 1) W)
    (ih : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
      [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
      [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)],
      ∀ h : finrank ℂ F = m + 1,
        chernClass F E V (m + 1) = (by omega : 2 * m + 2 = 2 * (m + 1)) ▸
          (TopCat.of B).uliftIntegralCohomologyEquiv (2 * m + 2) (complexEulerClass F E h)) :
    have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
    chernClass F ((f : X → B) *ᵖ E) V (m + 1 + 1) =
      (by omega : 2 * (m + 1) + 2 = 2 * (m + 1 + 1)) ▸
        (TopCat.of X).uliftIntegralCohomologyEquiv (2 * (m + 1) + 2)
          (complexEulerClass F ((f : X → B) *ᵖ E) hF) := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
    rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
  let := subbundleTopology F (F' := Fin 1 → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℂ) W
  have hWc : HasLocalSubbundleFrames F (Fin (m + 1)) fun x ↦ (W x)ᗮ := by
    simpa [hF] using hW.orthogonal
  let := subbundleTopology F (F' := Fin (m + 1) → ℂ) fun x ↦ (W x)ᗮ
  let := hWc.fiberBundle
  have := hWc.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin (m + 1) → ℂ) fun x ↦ (W x)ᗮ
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 1)) = finrank ℂ (Fin 1 → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) =
      finrank ℂ (Fin (m + 1) → ℂ)) := ⟨by simp⟩
  have : Fact (finrank ℂ V = finrank ℂ ((Fin 1 → ℂ) × (Fin (m + 1) → ℂ))) :=
    ⟨by simp [(Fact.out : finrank ℂ V = finrank ℂ F), hF, add_comm]⟩
  have (x : X) : FiniteDimensional ℂ (((f : X → B) *ᵖ E) x) :=
    VectorBundle.finiteDimensional ℂ F E (f x)
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousLinearEquiv_hermitianSum_of_isCompl
    (fun x ↦ (W x).isCompl_orthogonal)
    (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ) W).continuous
    (isEmbedding_totalSpace_subbundle F (Fin (m + 1) → ℂ) fun x ↦ (W x)ᗮ).continuous
  have hP : finrank ℂ ((Fin 1 → ℂ) × (Fin (m + 1) → ℂ)) = m + 1 + 1 := by
    simp [finrank_prod, add_comm]
  dsimp only
  rw [← chernClass_eq_of_continuousLinearEquiv (V' := V) hΦ,
    ← complexEulerClass_eq_of_fiberwise hF hP hΦ]
  exact topChernClass_line_hermitianSum_eq (V₂ := EuclideanSpace ℂ (Fin (m + 1))) (by simp)
    (by simp) hP (ih (by simp))

/-- The projective-relation top Chern class equals the Euler class of the canonically oriented
underlying real bundle. The displayed cast identifies degrees `2r + 2` and `2(r + 1)`; the native
coefficient equivalence retains integral torsion and the complex orientation's sign. -/
theorem chernClass_top_eq_uliftIntegralCohomologyEquiv_complexEulerClass {r : ℕ}
    (hF : finrank ℂ F = r + 1) :
    have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
    chernClass F E V (r + 1) =
      (by omega : 2 * r + 2 = 2 * (r + 1)) ▸
        (TopCat.of B).uliftIntegralCohomologyEquiv (2 * r + 2) (complexEulerClass F E hF) := by
  induction r using Nat.strong_induction_on generalizing B F E V with
  | _ r ih =>
    have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by
      rw [(Fact.out : finrank ℂ V = finrank ℂ F), hF]; omega)
    dsimp only
    cases r with
    | zero =>
      exact chernClass_one_eq_uliftIntegralCohomologyEquiv_complexEulerClass hF
    | succ m =>
      obtain ⟨X, _, _, f, -, hf, L, hL⟩ := exists_isOrthogonalLineSplitting_complex E hF
      apply (TopCat.singularCohomologyInjective_iff _).1 hf (2 * (m + 1 + 1))
      rw [← chernClass_pullback]
      rw [TopCat.singularCohomologyMap_cast
        (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (TopCat.ofHom f) (by omega : 2 * (m + 1) + 2 = 2 * (m + 1 + 1)),
        ← TopCat.uliftIntegralCohomologyEquiv_naturality, ← complexEulerClass_pullback]
      exact topChern_pullback_eq_of_hasLocalSubbundleFrames f hF (hL.hasLocalSubbundleFrames 0)
        fun h ↦ ih m (by omega) h

end Comparison

end TauCeti
