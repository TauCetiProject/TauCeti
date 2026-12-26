/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Map

/-!
# The complex span of a real line in a complex vector bundle

Let `E → B` be a complex vector bundle with fibre inner products, and `E_ℝ` the underlying real
vector bundle. A real line `ℓ` of a fibre `E b` spans the complex line `ℂ ℓ`, so there is a map over
`B` from the real projectivization of `E_ℝ` to the complex projectivization of `E`,

`TauCeti.ProjectiveBundle.spanComplex V : P(E_ℝ) → P(E)`, `ℓ ↦ ℂ ℓ`.

It is continuous, and natural for maps of projectivizations induced by fibrewise isometries and by
fibrewise injective linear maps. Pulling the projective relation of the Chern classes of `E` back
along it compares them with the Stiefel–Whitney classes of `E_ℝ`.

The real structures of `E` are taken as separate instances. The real inner products of the fibres
induce the same norms as the complex ones, so they are equal to the real parts of the complex ones,
but need not be so by definition.

The last result lifts maps along the span. If `L` is a real vector bundle over `Q`, and `L` maps
injectively into the complex lines of a map `g : Q → P(E)`, then the composite of `P(L) → Q` with
`g` factors through the span
(`TauCeti.ProjectiveBundle.exists_spanComplex_eq_comp_proj`).

## Main definitions and results

* `TauCeti.ProjectiveBundle.spanComplex`: the complex span of a real line.
* `TauCeti.ProjectiveBundle.spanComplex_lineOf`: the span of the real line of `v` is the complex
  line of `v`.
* `TauCeti.ProjectiveBundle.tautologicalLine_spanComplex`,
  `TauCeti.ProjectiveBundle.mem_tautologicalLine_spanComplex`: the tautological line of the span of
  `y` is the complex span of the tautological line of `y`, and contains it.
* `TauCeti.ProjectiveBundle.continuous_spanComplex`: the span is continuous.
* `TauCeti.ProjectiveBundle.spanComplex_map`, `TauCeti.ProjectiveBundle.spanComplex_mapOfInjective`:
  naturality.
* `TauCeti.ProjectiveBundle.exists_spanComplex_eq_comp_proj`: lifts along the span.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Stiefel–Whitney and Chern classes from the projective relations).
-/

public section

noncomputable section

open Bundle Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace ProjectiveBundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W] [Fact (finrank ℝ W = finrank ℝ F)]

variable (V) in
/-- **The complex span of a real line**, the map `P(E_ℝ) → P(E)` over `B` sending a real line `ℓ` of
a fibre of the complex vector bundle `E` to the complex line `ℂ ℓ`. Its body is exposed so that the
base point of the span of `y` is reducibly that of `y`. -/
@[expose, reducible] def spanComplex (y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)) :
    TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V) :=
  lineOf V ⟨y.proj, (fiberHomeomorph y.proj y.snd).rep⟩ (Projectivization.rep_ne_zero _)

omit [∀ x, IsScalarTower ℝ ℂ (E x)] in
/-- The complex span lies over the identity of `B`. -/
@[simp]
theorem proj_spanComplex (y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)) :
    (spanComplex V y).proj = y.proj :=
  (rfl)

/-- The complex span of a real line is the complex line of each of its nonzero vectors. -/
theorem spanComplex_eq_lineOf {y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)}
    {w : E y.proj} (hw : w ∈ tautologicalLine y) (hw₀ : w ≠ 0) :
    spanComplex V y = lineOf V ⟨y.proj, w⟩ hw₀ := by
  rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_smul hw₀
  exact (lineOf_eq_lineOf_iff _ _).2 ⟨(c : ℂ)⁻¹,
    (congrArg _ (algebraMap_smul ℂ c _).symm).trans (inv_smul_smul₀ hc _)⟩

/-- The complex span of the real line of `v` is the complex line of `v`. -/
@[simp]
theorem spanComplex_lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    spanComplex V (lineOf (𝕜 := ℝ) W v hv) = lineOf V v hv :=
  spanComplex_eq_lineOf (by
    rw [tautologicalLine_lineOf]; exact Submodule.mem_span_singleton_self _) hv

/-- **The tautological line of the complex span.** The tautological line of the span of `y` is the
complex span of the tautological line of `y`.

Not `@[simp]`: `spanComplex` is reducible, so simp already rewrites the left-hand side to the span
of a representative by `TauCeti.ProjectiveBundle.tautologicalLine_fiberHomeomorph_symm`. -/
theorem tautologicalLine_spanComplex (y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)) :
    tautologicalLine (spanComplex V y) =
      Submodule.span ℂ (tautologicalLine y : Set (E y.proj)) := by
  rw [tautologicalLine_eq_span_rep y, Submodule.span_span_of_tower]
  exact tautologicalLine_lineOf _ _

/-- The vectors of the tautological line of `y` lie on the tautological line of its complex
span. -/
theorem mem_tautologicalLine_spanComplex {y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)}
    {w : E y.proj} (hw : w ∈ tautologicalLine y) : w ∈ tautologicalLine (spanComplex V y) := by
  rw [tautologicalLine_spanComplex]
  exact Submodule.subset_span hw

/-- The complex span is continuous. -/
theorem continuous_spanComplex :
    Continuous (spanComplex V : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W) → _) :=
  continuous_of_continuous_comp_lineOf <| continuous_lineOf.congr fun v ↦
    (spanComplex_lineOf v.val v.property).symm

section Map

variable {B' : Type*} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F']
  [FiniteDimensional ℂ F'] [FiniteDimensional ℝ F']

/-- **Naturality of the complex span for fibrewise isometries.** Here `Φ` is a family of complex
linear isometries over `g`, and `Ψ` consists of the same maps as real linear isometries. -/
theorem spanComplex_map
    {E' : B' → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [∀ x, InnerProductSpace ℝ (E' x)] [∀ x, IsScalarTower ℝ ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E']
    [Fact (finrank ℂ V = finrank ℂ F')] [Fact (finrank ℝ W = finrank ℝ F')]
    (g : C(B', B)) (Φ : ∀ b, E' b ≃ₗᵢ[ℂ] E (g b)) (Ψ : ∀ b, E' b ≃ₗᵢ[ℝ] E (g b))
    (h : ∀ b v, Ψ b v = Φ b v) (y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F' E' W)) :
    spanComplex V (map F F' W g Ψ y) = map F F' V g Φ (spanComplex V y) := by
  rw [← lineOf_rep y, map_lineOf, spanComplex_lineOf, spanComplex_lineOf, map_lineOf]
  exact lineOf_congr (congrArg _ (h _ _)) _

/-- **Naturality of the complex span for fibrewise injective maps.** Here `φ` is a family of
injective complex linear maps, and `ψ` consists of the same maps as real linear maps. -/
theorem spanComplex_mapOfInjective
    {E' : B → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [∀ x, InnerProductSpace ℝ (E' x)] [∀ x, IsScalarTower ℝ ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E']
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
    [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
    [FiniteDimensional ℝ W'] [Fact (finrank ℝ W' = finrank ℝ F')]
    (φ : ∀ b, E b →ₗ[ℂ] E' b) (hφ : ∀ b, Function.Injective (φ b))
    (ψ : ∀ b, E b →ₗ[ℝ] E' b) (hψ : ∀ b, Function.Injective (ψ b)) (h : ∀ b v, ψ b v = φ b v)
    (y : TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)) :
    spanComplex V' (mapOfInjective F' W' ψ hψ y) =
      mapOfInjective F' V' φ hφ (spanComplex V y) := by
  rw [← lineOf_rep y, mapOfInjective_lineOf, spanComplex_lineOf, spanComplex_lineOf,
    mapOfInjective_lineOf]
  exact lineOf_congr (congrArg _ (h _ _)) _

end Map

section Lift

variable {Q : Type*} [TopologicalSpace Q] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {L : Q → Type*} [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [TopologicalSpace (TotalSpace G L)] [FiberBundle G L] [VectorBundle ℝ G L]
  [ContinuousFiberNorm G L] [FiniteDimensional ℝ G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [FiniteDimensional ℝ U] [Fact (finrank ℝ U = finrank ℝ G)]

variable (W) in
/-- **Lifts along the complex span.** Let `ψ x : L x → E (g x)` be injective real linear maps from
the fibres of a real vector bundle `L` over `Q`, continuous on total spaces, with values in the
complex lines of a map `g : Q → P(E)`. Then the composite of the projection `P(L) → Q` with `g`
factors through the complex span: a real line `ℓ` of `L x` goes to the real line `ψ ℓ`, whose span
is `g x`. -/
theorem exists_spanComplex_eq_comp_proj
    (g : Q → TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))
    (ψ : ∀ x, L x →ₗ[ℝ] E (g x).proj) (hψ : ∀ x, Function.Injective (ψ x))
    (hmem : ∀ x v, ψ x v ∈ tautologicalLine (g x))
    (hc : Continuous fun v : TotalSpace G L ↦ TotalSpace.mk' F (g v.proj).proj (ψ v.proj v.snd)) :
    ∃ t : C(TotalSpace (ℙ ℝ U) (ProjectiveBundle ℝ G L U),
        TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W)),
      ∀ y, spanComplex V (t y) = g y.proj := by
  let t (y : TotalSpace (ℙ ℝ U) (ProjectiveBundle ℝ G L U)) :
      TotalSpace (ℙ ℝ W) (ProjectiveBundle ℝ F E W) :=
    lineOf W (TotalSpace.mk' F (g y.proj).proj (ψ _ (fiberHomeomorph y.proj y.snd).rep))
      ((map_ne_zero_iff _ (hψ _)).2 (Projectivization.rep_ne_zero _))
  have ht (v : TotalSpace G L) (hv : v.snd ≠ 0) : t (lineOf U v hv) =
      lineOf W (TotalSpace.mk' F (g v.proj).proj (ψ _ v.snd))
        ((map_ne_zero_iff _ (hψ _)).2 hv) := by
    have h := rep_mem_tautologicalLine (lineOf (𝕜 := ℝ) U v hv)
    rw [tautologicalLine_lineOf, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact (lineOf_eq_lineOf_iff _ _).2 ⟨c, (map_smul (ψ v.proj) c _).symm.trans (congrArg _ hc)⟩
  refine ⟨⟨t, continuous_of_continuous_comp_lineOf ?_⟩, fun y ↦ ?_⟩
  · exact (continuous_lineOf.comp ((hc.comp continuous_subtypeVal).subtype_mk
      fun v ↦ (map_ne_zero_iff _ (hψ _)).2 v.property)).congr fun v ↦ (ht v.val v.property).symm
  · exact (spanComplex_lineOf _ _).trans (lineOf_eq_of_mem_tautologicalLine (hmem _ _) _)

end Lift

end ProjectiveBundle

end TauCeti
