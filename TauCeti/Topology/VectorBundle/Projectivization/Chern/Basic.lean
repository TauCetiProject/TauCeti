/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.Topology.VectorBundle.Projectivization.ComplexLineClass
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.DegreeTwo
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.VectorBundle.Projectivization.ModelChange

/-!
# Chern classes from the projective relation

Let `E → B` be a complex vector bundle of rank `n` with fibre inner products over a compact base
`B`, `P(E)` its projectivization, with projection `π : P(E) → B`, and `a ∈ H²(P(E); ℤ)` the line
class of `P(E)`, the first Chern class of its tautological line bundle
(`TauCeti.ProjectiveBundle.complexLineClass`). By the Leray–Hirsch theorem the classes
`1, a, …, aⁿ⁻¹` are a basis of `H*(P(E); ℤ)` over `H*(B; ℤ)`, so for `n ≥ 1` there are unique
classes `cᵢ(E) ∈ H²ⁱ(B; ℤ)`, `1 ≤ i ≤ n`, with

`aⁿ - π^* c₁(E) aⁿ⁻¹ + ⋯ + (-1)ⁿ π^* cₙ(E) = 0`

in the even cohomology ring `⨁ i, H²ⁱ(P(E); ℤ)`, which is commutative (Hatcher, *Vector Bundles and
K-Theory*, §3.1). These are the **Chern classes** of `E` (`TauCeti.chernClass`). The class `c₀(E)`
is `1`, and `cᵢ(E) = 0` for `i` above the rank (`TauCeti.chernClass_eq_zero_of_finrank_lt`); in rank
`0` the projectivization is empty, no coefficient is read from it, and every positive class
vanishes, so the total class is `1` (`TauCeti.totalChernClass_eq_one_of_finrank_eq_zero`). The signs
are those of the class of the tautological sub-line: for a line bundle the relation reads
`a - π^* c₁(E) = 0`, and `c₁(E)` is `TauCeti.firstChernClass F E`, the Euler class of the underlying
oriented real plane bundle
(`TauCeti.chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass`). For bundles of higher
rank the coefficient `TauCeti.chernClass F E V 1` is not compared here with
`TauCeti.firstChernClass`, the first Chern class of the determinant line.

The classes are natural: a map `E' → E` over a continuous map `g : B' → B` of compact spaces that is
an isomorphism on each fibre induces a map of projectivizations over `g` pulling the line class back
to the line class, so it carries the projective relation of `E` to that of `E'`. Changing the model
space `V`, used only to build `P(E)`, also preserves the line class, so the classes do not depend on
it. The total Chern class is natural as well.

## Main definitions

* `TauCeti.chernClass F E V i`: the `i`-th Chern class `cᵢ(E) ∈ H²ⁱ(B; ℤ)`.
* `TauCeti.chernRelation F E V g α`: the class `∑_{k ≤ n} (-1)ᵏ g^* cₖ(E) αⁿ⁻ᵏ` of the even
  cohomology ring of `Y`, for `g : Y → B` and `α ∈ H²(Y; ℤ)`.
* `TauCeti.totalChernClass F E V`: the total Chern class `1 + c₁(E) + ⋯ + cₙ(E)`.

## Main results

* `TauCeti.chernRelation_projHom_complexLineClass`: the projective relation.
* `TauCeti.eq_chernClass_of_sum_eq_zero`: the Chern classes are the only classes satisfying it.
* `TauCeti.chernClass_eq_zero_of_finrank_lt`: `cᵢ(E) = 0` above the rank.
* `TauCeti.chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass`: for a line bundle,
  `c₁(E)` is the first Chern class defined as an Euler class.
* `TauCeti.singularCohomologyMap_chernClass`, `TauCeti.chernClass_eq_of_continuousLinearEquiv`,
  `TauCeti.chernClass_pullback`: naturality.
* `TauCeti.evenSingularCohomologyAlgHom_totalChernClass`,
  `TauCeti.totalChernClass_eq_of_continuousLinearEquiv`, `TauCeti.totalChernClass_pullback`:
  naturality of the total Chern class.
* `TauCeti.totalChernClass_eq_one_add_of_finrank_eq_one`: `c(E) = 1 + c₁(E)` for a line bundle.
* `TauCeti.chernClass_modelSpace_eq`: independence of the model space.
* `TauCeti.chernClass_trivial_eq_zero`, `TauCeti.chernClass_eq_zero_of_continuousLinearEquiv`: the
  positive classes of a trivial bundle, and of a bundle with a continuous frame, vanish.

The Whitney sum formula is in `TauCeti.Topology.VectorBundle.Projectivization.Chern.WhitneySum`.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the definition of the Chern classes by the projective relation).
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France 86 (1958), 137–154
  (the projective definition of characteristic classes).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module DirectSum
open scoped LinearAlgebra.Projectivization

namespace TauCeti

open ProjectiveBundle

-- Cohomology with unit coefficients `ℤ` is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear` of a category of modules, which the cohomology rings use.
attribute [local instance 1100] ModuleCat.instLinear

/-- The even integral cohomology `i ↦ H²ⁱ(X; ℤ)`, graded by `i`. -/
local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)]

/-! ### The coordinates of the top power of the line class -/

section Coordinates

variable [CompactSpace B]

/-- The classes `bᵢ` of the base with `a^{N + 1} = ∑_{i ≤ N} π^* bᵢ a^{N - i}`, for a bundle of rank
`N + 1` with line class `a`. -/
private theorem existsUnique_coordinates {N : ℕ} (hN : finrank ℂ F = N + 1) :
    ∃! b : ∀ i : Fin (N + 1), evenH(TopCat.of B) (i + 1),
      ∑ i : Fin (N + 1), TopCat.evenSingularCohomologyAlgHom (projHom ℂ F E V)
          (of evenH(TopCat.of B) (i + 1) (b i)) * of evenH(TopCat.of _) 1
            (complexLineClass F E V) ^ (N - i) =
        of evenH(TopCat.of _) 1 (complexLineClass F E V) ^ (N + 1) := by
  have h := TopCat.existsUnique_sum_evenSingularCohomologyAlgHom_mul_pow_eq (projHom ℂ F E V)
    (complexLineClass F E V) (lerayHirsch_singularCohomologyPow_complexLineClass_bijective hN _)
    (TopCat.singularCohomologyPow (complexLineClass F E V) (N + 1) (mul_comm _ _))
  rwa [TopCat.of_singularCohomologyPow_evenSingularCohomology] at h

variable (F E V) in
/-- The **`i`-th Chern class** `cᵢ(E) ∈ H²ⁱ(B; ℤ)` of a complex vector bundle `E` of rank `n` with
fibre inner products over a compact base `B`, from the projective relation: `c₀(E) = 1`,
`cᵢ(E) = 0` for `i > n`, and `c₁(E), …, cₙ(E)` are the unique classes with
`aⁿ - c₁(E) aⁿ⁻¹ + ⋯ + (-1)ⁿ cₙ(E) = 0`
(`TauCeti.chernRelation_projHom_complexLineClass`,
`TauCeti.eq_chernClass_of_sum_eq_zero`), where `a` is the line class of the projectivization `P(E)`,
the first Chern class of its tautological line bundle. The projectivization is formed with the
auxiliary model space `V`, on which the classes do not depend
(`TauCeti.chernClass_modelSpace_eq`). -/
def chernClass : (i : ℕ) →
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * i)
  | 0 => (TopCat.of B).singularCohomologyZeroOne
  | i + 1 =>
    if h : i + 1 ≤ finrank ℂ F then
      (-1 : ℤ) ^ i • (existsUnique_coordinates (F := F) (E := E) (V := V) (N := finrank ℂ F - 1)
        (by omega)).choose ⟨i, by omega⟩
    else 0

/-- The Chern class `c₀(E)` is the unit `1 ∈ H⁰(B; ℤ)`. -/
@[simp]
theorem chernClass_zero :
    chernClass F E V 0 = (TopCat.of B).singularCohomologyZeroOne := (rfl)

/-- The Chern classes vanish above the rank. -/
theorem chernClass_eq_zero_of_finrank_lt {i : ℕ} (h : finrank ℂ F < i) :
    chernClass F E V i = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [chernClass, dite_eq_right (by omega)]

end Coordinates

/-! ### The projective relation -/

section Relation

omit [ContinuousFiberNorm F E] in
/-- For classes `dₖ ∈ H²ᵏ(B; ℤ)` with `d₀ = 1`, the alternating sum
`∑_{k ≤ N + 1} (-1)ᵏ g^* dₖ α^{N + 1 - k}` vanishes exactly when
`α^{N + 1} = ∑_{i ≤ N} g^* ((-1)ⁱ d_{i + 1}) α^{N - i}`. -/
private theorem sum_range_eq_zero_iff {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B) {N : ℕ}
    (α : ⨁ i, evenH(Y) i) (d : ∀ k, evenH(TopCat.of B) k)
    (h0 : of evenH(TopCat.of B) 0 (d 0) = 1) :
    ∑ k ∈ Finset.range (N + 1 + 1), (-1) ^ k * TopCat.evenSingularCohomologyAlgHom g
        (of evenH(TopCat.of B) k (d k)) * α ^ (N + 1 - k) = 0 ↔
      ∑ i : Fin (N + 1), TopCat.evenSingularCohomologyAlgHom g (of evenH(TopCat.of B) (i + 1)
        ((-1 : ℤ) ^ (i : ℕ) • d (i + 1))) * α ^ (N - i) = α ^ (N + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range, h0, map_one, pow_zero, one_mul, one_mul,
    Nat.sub_zero]
  have h : ∀ i : Fin (N + 1), (-1) ^ (i + 1 : ℕ) * TopCat.evenSingularCohomologyAlgHom g
      (of evenH(TopCat.of B) (i + 1) (d (i + 1))) * α ^ (N + 1 - (i + 1)) =
      -(TopCat.evenSingularCohomologyAlgHom g (of evenH(TopCat.of B) (i + 1)
        ((-1 : ℤ) ^ (i : ℕ) • d (i + 1))) * α ^ (N - i)) := fun i ↦ by
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, Nat.add_sub_add_right]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_neg_distrib, neg_add_eq_zero]

variable [CompactSpace B]

variable (F E V) in
/-- **The projective relation of `E` in an even cohomology ring.** For `E` of rank `n`, a map
`g : Y → B` and a class `α ∈ H²(Y; ℤ)`, the class
`∑_{k ≤ n} (-1)ᵏ g^* cₖ(E) αⁿ⁻ᵏ = αⁿ - g^* c₁(E) αⁿ⁻¹ + ⋯ + (-1)ⁿ g^* cₙ(E)` of the even integral
cohomology ring of `Y`. For the projection `π : P(E) → B` and the line class it vanishes
(`TauCeti.chernRelation_projHom_complexLineClass`). -/
def chernRelation {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    ⨁ i, evenH(Y) i :=
  ∑ k ∈ Finset.range (finrank ℂ F + 1), (-1) ^ k * TopCat.evenSingularCohomologyAlgHom g
    (of evenH(TopCat.of B) k (chernClass F E V k)) * of evenH(Y) 1 α ^ (finrank ℂ F - k)

/-- The projective relation of `E` transported along `g` and evaluated at `α` is
`∑_{k ≤ n} (-1)ᵏ g^* cₖ(E) αⁿ⁻ᵏ`. -/
theorem chernRelation_def {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    chernRelation F E V g α =
      ∑ k ∈ Finset.range (finrank ℂ F + 1), (-1) ^ k * TopCat.evenSingularCohomologyAlgHom g
        (of evenH(TopCat.of B) k (chernClass F E V k)) * of evenH(Y) 1 α ^ (finrank ℂ F - k) :=
  (rfl)

/-- **Naturality of the projective relation.** Pulled back along `f : Z → Y`, the relation
transported along `g : Y → B` and evaluated at `α` is the relation transported along `f ≫ g` and
evaluated at `f^* α`. -/
theorem evenSingularCohomologyAlgHom_chernRelation {Y Z : TopCat.{0}} (f : Z ⟶ Y)
    (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    TopCat.evenSingularCohomologyAlgHom f (chernRelation F E V g α) =
      chernRelation F E V (f ≫ g) (TopCat.singularCohomologyMap f 2 α) := by
  rw [chernRelation_def, chernRelation_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one,
    TopCat.evenSingularCohomologyAlgHom_comp, AlgHom.comp_apply]
  exact congrArg (_ * · ^ _) (TopCat.evenSingularCohomologyAlgHom_of f (i := 1) α)

/-- **The projective relation of `E`.** For a complex vector bundle `E` of rank `n` with fibre inner
products over a compact base, with projection `π : P(E) → B` and line class `a = c₁(H)` of its
projectivization,

`aⁿ - π^* c₁(E) aⁿ⁻¹ + ⋯ + (-1)ⁿ π^* cₙ(E) = 0`

in the even integral cohomology ring of `P(E)`. -/
theorem chernRelation_projHom_complexLineClass :
    chernRelation F E V (projHom ℂ F E V) (complexLineClass F E V) = 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℂ F) with hF | hF
  · have : IsEmpty (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))) :=
      isEmpty_totalSpace_of_finrank_eq_zero hF
    have (i : ℕ) : Subsingleton (evenH(TopCat.of (TotalSpace (ℙ ℂ V)
        (ProjectiveBundle ℂ F E V))) i) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
    exact DFinsupp.ext fun i ↦ Subsingleton.elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  rw [chernRelation_def, hN, sum_range_eq_zero_iff _ _ _
    (by rw [chernClass_zero]; exact (TopCat.of B).one_evenSingularCohomology.symm)]
  obtain rfl : N = finrank ℂ F - 1 := by omega
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (existsUnique_coordinates hN).choose_spec.1
  rw [chernClass, dite_eq_left (by omega), smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul]

/-- **The projective relation of `E` is the only one.** If classes `dₖ ∈ H²ᵏ(B; ℤ)` with `d₀ = 1`
satisfy `∑_{k ≤ n} (-1)ᵏ π^* dₖ aⁿ⁻ᵏ = 0` in the even integral cohomology ring of `P(E)`, for `E` of
rank `n`, then `dₖ = cₖ(E)` for `k ≤ n`. -/
theorem eq_chernClass_of_sum_eq_zero
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) (2 * k))
    (h0 : d 0 = (TopCat.of B).singularCohomologyZeroOne)
    (h : ∑ k ∈ Finset.range (finrank ℂ F + 1), (-1) ^ k *
      TopCat.evenSingularCohomologyAlgHom (projHom ℂ F E V) (of evenH(TopCat.of B) k (d k)) *
        of evenH(TopCat.of _) 1 (complexLineClass F E V) ^ (finrank ℂ F - k) = 0)
    {k : ℕ} (hk : k ≤ finrank ℂ F) :
    d k = chernClass F E V k := by
  rcases k with _ | j
  · exact h0
  obtain ⟨N, hN⟩ : ∃ N, finrank ℂ F = N + 1 := ⟨finrank ℂ F - 1, by omega⟩
  have hd := h
  have hc := chernRelation_projHom_complexLineClass (F := F) (E := E) (V := V)
  rw [chernRelation_def, hN, sum_range_eq_zero_iff _ _ _
    (by rw [chernClass_zero]; exact (TopCat.of B).one_evenSingularCohomology.symm)] at hc
  rw [hN, sum_range_eq_zero_iff _ _ _
    (by rw [h0]; exact (TopCat.of B).one_evenSingularCohomology.symm)] at hd
  -- Both families, with signs, are the coordinates of `a^{N + 1}`.
  have key := congrFun ((existsUnique_coordinates hN).unique hd hc) ⟨j, by omega⟩
  have := congrArg ((-1 : ℤ) ^ j • ·) key
  simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using this

end Relation

/-! ### The total Chern class -/

section Total

variable [CompactSpace B]

variable (F E V) in
/-- The **total Chern class** `c(E) = 1 + c₁(E) + ⋯ + cₙ(E)` of a complex vector bundle `E` of rank
`n`, in the even integral cohomology ring of the base. -/
def totalChernClass : ⨁ i, evenH(TopCat.of B) i :=
  ∑ k ∈ Finset.range (finrank ℂ F + 1), of evenH(TopCat.of B) k (chernClass F E V k)

/-- The total Chern class is the sum of the Chern classes up to the rank. -/
theorem totalChernClass_def : totalChernClass F E V =
    ∑ k ∈ Finset.range (finrank ℂ F + 1), of evenH(TopCat.of B) k (chernClass F E V k) :=
  (rfl)

/-- The component of the total Chern class of index `i` is the `i`-th Chern class. -/
@[simp]
theorem totalChernClass_apply (i : ℕ) : totalChernClass F E V i = chernClass F E V i := by
  rw [totalChernClass, DirectSum.sum_apply]
  rcases le_or_gt i (finrank ℂ F) with hi | hi
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ DirectSum.of_eq_of_ne _ _ _ hk.symm)
      (fun h ↦ (h (Finset.mem_range.2 (by omega))).elim)]
    exact DirectSum.of_eq_same _ _
  · rw [chernClass_eq_zero_of_finrank_lt hi]
    exact Finset.sum_eq_zero fun k hk ↦
      DirectSum.of_eq_of_ne _ _ _ (by have := Finset.mem_range.1 hk; omega)

/-- The total Chern class of a bundle of rank `0` is `1`. -/
theorem totalChernClass_eq_one_of_finrank_eq_zero (h : finrank ℂ F = 0) :
    totalChernClass F E V = 1 := by
  rw [totalChernClass, h, zero_add, Finset.sum_range_one, chernClass_zero]
  exact (TopCat.of B).one_evenSingularCohomology.symm

/-- The total Chern class of a line bundle is `1 + c₁`. -/
theorem totalChernClass_eq_one_add_of_finrank_eq_one (h : finrank ℂ F = 1) :
    totalChernClass F E V = 1 + of evenH(TopCat.of B) 1 (chernClass F E V 1) := by
  rw [totalChernClass, h, Finset.sum_range_succ, Finset.sum_range_one, chernClass_zero,
    ← (TopCat.of B).one_evenSingularCohomology]

end Total

/-! ### Line bundles -/

section Line

variable [CompactSpace B]

/-- **The first Chern class of a line bundle.** For a complex line bundle `E` over a compact base,
the class `c₁(E)` of the projective relation is `TauCeti.firstChernClass F E`, the Euler class of
the underlying oriented real plane bundle, transported to coefficients in `𝟙_ (ModuleCat ℤ)`. -/
theorem chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass (h : finrank ℂ F = 1) :
    chernClass F E V 1 = (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E) := by
  -- The projection `P(E) → B` pulls `c₁(E)` back to the line class
  -- (`TauCeti.ProjectiveBundle.complexLineClass_eq_singularCohomologyMap_projHom`), so the
  -- projective relation reads `a - π^* c₁(E) = 0`.
  let d : ∀ k, evenH(TopCat.of B) k
    | 0 => (TopCat.of B).singularCohomologyZeroOne
    | 1 => (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass F E)
    | _ + 2 => 0
  refine (eq_chernClass_of_sum_eq_zero (F := F) (E := E) (V := V) d rfl ?_ h.ge).symm
  have h0 : of evenH(TopCat.of B) 0 (d 0) = 1 := (TopCat.of B).one_evenSingularCohomology.symm
  have h1 : TopCat.evenSingularCohomologyAlgHom (projHom ℂ F E V) (of evenH(TopCat.of B) 1 (d 1)) =
      of evenH(TopCat.of _) 1 (complexLineClass F E V) := by
    rw [complexLineClass_eq_singularCohomologyMap_projHom h]
    exact TopCat.evenSingularCohomologyAlgHom_of _ _
  simp only [h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, map_one]
  ring

end Line

/-! ### Naturality -/

section Naturality

variable [CompactSpace B] {B' : Type} [TopologicalSpace B'] [CompactSpace B'] {F' : Type}
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℂ F' E'] [ContinuousFiberNorm F' E'] [FiniteDimensional ℂ F']
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]

/-- **Maps of projectivizations preserving the line class carry Chern classes to Chern classes.** If
a map `m : P(E') → P(E)` over `g : B' → B`, for bundles of the same rank, pulls the line class back
to the line class, then `g^* cᵢ(E) = cᵢ(E')`: `m` carries the projective relation of `E` to a
relation of the same form for `E'` with coefficients `g^* cᵢ(E)`, and the projective relation of
`E'` is the only one. -/
private theorem singularCohomologyMap_chernClass_of_complexLineClass
    (hF : finrank ℂ F' = finrank ℂ F) {g : TopCat.of B' ⟶ TopCat.of B}
    {m : TopCat.of (TotalSpace (ℙ ℂ V') (ProjectiveBundle ℂ F' E' V')) ⟶
      TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))}
    (hm : m ≫ projHom ℂ F E V = projHom ℂ F' E' V' ≫ g)
    (ha : TopCat.singularCohomologyMap m 2 (complexLineClass F E V) = complexLineClass F' E' V')
    (i : ℕ) :
    TopCat.singularCohomologyMap g (2 * i) (chernClass F E V i) = chernClass F' E' V' i := by
  rcases le_or_gt i (finrank ℂ F') with hi | hi
  swap
  · rw [chernClass_eq_zero_of_finrank_lt hi, chernClass_eq_zero_of_finrank_lt (hF ▸ hi), map_zero]
  refine eq_chernClass_of_sum_eq_zero (F := F') (E := E') (V := V')
    (fun k ↦ TopCat.singularCohomologyMap g (2 * k) (chernClass F E V k)) ?_ ?_ hi
  · rw [chernClass_zero]
    exact singularCohomologyMap_singularCohomologyZeroOne g
  · have h := evenSingularCohomologyAlgHom_chernRelation (F := F) (E := E) (V := V) m
      (projHom ℂ F E V) (complexLineClass F E V)
    rw [chernRelation_projHom_complexLineClass, map_zero, ha, hm, chernRelation_def] at h
    rw [h, hF]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TopCat.evenSingularCohomologyAlgHom_comp, AlgHom.comp_apply]
    exact congrArg (_ * TopCat.evenSingularCohomologyAlgHom _ · * _)
      (TopCat.evenSingularCohomologyAlgHom_of g _).symm

/-- **The Chern classes do not depend on the model space.** The classes `cᵢ(E)` defined through the
projectivization built on frames modelled on `V` are those defined through frames modelled on any
other inner product space `V'` of the rank of `E`. -/
theorem chernClass_modelSpace_eq {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F)] (i : ℕ) :
    chernClass F E V i = chernClass F E V' i := by
  have h := singularCohomologyMap_chernClass_of_complexLineClass (F := F) (E := E) (V := V)
    (F' := F) (E' := E) (V' := V') rfl (g := 𝟙 _)
    (m := TopCat.ofHom ⟨modelChange V, continuous_modelChange V⟩) rfl
    singularCohomologyMap_modelChange_complexLineClass i
  rwa [TopCat.singularCohomologyMap_id] at h

/-- **Chern classes of a pullback.** For a continuous map `g : B' → B` of compact spaces,
`cᵢ(g^* E) = g^* cᵢ(E)` for every `i`. -/
@[simp]
theorem chernClass_pullback (g : C(B', B)) (i : ℕ) :
    chernClass F ((g : B' → B) *ᵖ E) V i =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * i) (chernClass F E V i) := by
  -- The identities of the fibres are isometries `(g^* E) b ≃ E (g b)`, which induce a map
  -- `P(g^* E) → P(E)` over `g` preserving the line class.
  let Φ (b : B') : ((g : B' → B) *ᵖ E) b ≃ₗᵢ[ℂ] E (g b) := LinearIsometryEquiv.refl ℂ (E (g b))
  have hΦ : Continuous fun x : TotalSpace F ((g : B' → B) *ᵖ E) ↦
      TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd) := Pullback.continuous_lift F E g
  exact (singularCohomologyMap_chernClass_of_complexLineClass rfl
    (m := TopCat.ofHom ⟨ProjectiveBundle.map F F V g Φ, ProjectiveBundle.continuous_map g Φ hΦ⟩)
    rfl (singularCohomologyMap_map_complexLineClass hΦ) i).symm

/-- **Isomorphic bundles have the same Chern classes.** For continuous linear equivalences
`Φ b : E' b ≃L E b` of the fibres of two bundles over the same compact base, continuous as a map of
total spaces, `cᵢ(E') = cᵢ(E)` for every `i`: the induced map `P(E') → P(E)` over the identity
pulls the line class back to the line class. -/
theorem chernClass_eq_of_continuousLinearEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℂ] E b}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F x.proj (Φ x.proj x.snd))
    (i : ℕ) : chernClass F' E' V' i = chernClass F E V i := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · exact (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (TopCat.of B) (2 * i))).elim _ _
  -- The fibres `E' b ≃ E b` have the dimension of both `F'` and `F`.
  have hF : finrank ℂ F' = finrank ℂ F :=
    (VectorBundle.finrank_eq ℂ F' E' b).symm.trans
      ((Φ b).toLinearEquiv.finrank_eq.trans (VectorBundle.finrank_eq ℂ F E b))
  have h := singularCohomologyMap_chernClass_of_complexLineClass (F := F) (E := E) (V := V)
    (F' := F') (E' := E') (V' := V') hF (g := 𝟙 _)
    (m := TopCat.ofHom ⟨mapOfInjective F V (fun b ↦ (Φ b).toLinearEquiv.toLinearMap)
      (fun b ↦ (Φ b).injective), continuous_mapOfInjective _ _ hΦ⟩) rfl
    (singularCohomologyMap_mapOfInjective_complexLineClass hΦ) i
  rw [TopCat.singularCohomologyMap_id] at h
  exact h.symm

/-- **Isomorphic bundles have the same total Chern class.** For continuous linear equivalences
`Φ b : E' b ≃L E b` of the fibres of two bundles over the same compact base, continuous as a map of
total spaces, `c(E') = c(E)`. -/
theorem totalChernClass_eq_of_continuousLinearEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃L[ℂ] E b}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F x.proj (Φ x.proj x.snd)) :
    totalChernClass F' E' V' = totalChernClass F E V :=
  DirectSum.ext fun i ↦ by
    rw [totalChernClass_apply, totalChernClass_apply,
      chernClass_eq_of_continuousLinearEquiv (V := V) (V' := V') hΦ]

/-- **Naturality of the Chern classes.** Let `g : B' → B` be a continuous map of compact spaces and
`Φ b : E' b ≃L E (g b)` continuous linear equivalences of the fibres, continuous as a map of total
spaces. Then `g^* cᵢ(E) = cᵢ(E')` for every `i`. -/
theorem singularCohomologyMap_chernClass {g : C(B', B)} {Φ : ∀ b, E' b ≃L[ℂ] E (g b)}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * i) (chernClass F E V i) =
      chernClass F' E' V' i := by
  -- The maps `Φ b` are an isomorphism from `E'` to `g^* E` over the identity.
  have hΦ' : Continuous fun x : TotalSpace F' E' ↦
      TotalSpace.mk' F (E := (g : B' → B) *ᵖ E) x.proj (Φ x.proj x.snd) :=
    (inducing_pullbackTotalSpaceEmbedding F E g).continuous_iff.2
      ((FiberBundle.continuous_proj F' E').prodMk hΦ)
  rw [← chernClass_pullback]
  exact (chernClass_eq_of_continuousLinearEquiv (E := (g : B' → B) *ᵖ E) (Φ := Φ) hΦ' i).symm

/-- **Naturality of the total Chern class.** For continuous linear equivalences
`Φ b : E' b ≃L E (g b)` of the fibres over a continuous map `g : B' → B` of compact spaces,
continuous as a map of total spaces, `g^* c(E) = c(E')`. -/
theorem evenSingularCohomologyAlgHom_totalChernClass {g : C(B', B)}
    {Φ : ∀ b, E' b ≃L[ℂ] E (g b)}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd)) :
    TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom g) (totalChernClass F E V) =
      totalChernClass F' E' V' :=
  DirectSum.ext fun i ↦ by
    rw [TopCat.evenSingularCohomologyAlgHom_apply, totalChernClass_apply, totalChernClass_apply,
      singularCohomologyMap_chernClass (V' := V') hΦ]

/-- **Total Chern class of a pullback.** For a continuous map `g : B' → B` of compact spaces,
`c(g^* E) = g^* c(E)`. -/
@[simp]
theorem totalChernClass_pullback (g : C(B', B)) :
    totalChernClass F ((g : B' → B) *ᵖ E) V =
      TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom g) (totalChernClass F E V) :=
  DirectSum.ext fun i ↦ by
    rw [TopCat.evenSingularCohomologyAlgHom_apply, totalChernClass_apply, totalChernClass_apply,
      chernClass_pullback]

end Naturality

/-! ### Trivial bundles -/

/-- **The Chern classes of a trivial bundle vanish in positive degrees.** For the trivial bundle
`B × F` over a compact space, `cᵢ = 0` for `i ≠ 0`. -/
theorem chernClass_trivial_eq_zero (B : Type) [TopologicalSpace B] [CompactSpace B]
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] [Fact (finrank ℂ V = finrank ℂ F)] {i : ℕ} (hi : i ≠ 0) :
    chernClass F (Trivial B F) V i = 0 := by
  -- The trivial bundle is the pullback of the bundle `F` over a point along the constant map, and
  -- the cohomology of a point vanishes in positive degrees.
  have hΦ : Continuous fun x : TotalSpace F (Trivial B F) ↦
      TotalSpace.mk' F (E := Trivial Unit F) (ContinuousMap.const B () x.proj)
        (ContinuousLinearEquiv.refl ℂ F x.snd) :=
    (Trivial.isInducing_toProd Unit F).continuous_iff.2
      (continuous_const.prodMk (continuous_snd.comp (Trivial.isInducing_toProd B F).continuous))
  rw [← singularCohomologyMap_chernClass (E := Trivial Unit F) (V := V) (E' := Trivial B F)
    (V' := V) (g := ContinuousMap.const B ()) (Φ := fun _ ↦ .refl ℂ F) hΦ i]
  have : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_point
    (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
    (TopCat.of Unit) (n := 2 * i) (by omega))
  rw [Subsingleton.elim (chernClass F (Trivial Unit F) V i) 0, map_zero]

/-- **A bundle with a continuous frame has vanishing Chern classes in positive degrees.** If
continuous linear equivalences `Φ b : E b ≃L F'` onto a fixed inner product space `F'` vary
continuously on the total space, then `cᵢ(E) = 0` for `i ≠ 0`. -/
theorem chernClass_eq_zero_of_continuousLinearEquiv [CompactSpace B] {F' : Type}
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (Φ : ∀ b, E b ≃L[ℂ] F') (hΦ : Continuous fun v : TotalSpace F E ↦ Φ v.proj v.snd) {i : ℕ}
    (hi : i ≠ 0) : chernClass F E V i = 0 := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · exact (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (TopCat.of B) (2 * i))).elim _ _
  -- The fibres of `E` have the dimension of both `F` and `F'`.
  have : Fact (finrank ℂ V = finrank ℂ F') :=
    ⟨(Fact.out : finrank ℂ V = finrank ℂ F).trans
      ((VectorBundle.finrank_eq ℂ F E b).symm.trans (Φ b).toLinearEquiv.finrank_eq)⟩
  have hΦ' : Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' F' (E := Trivial B F') v.proj (Φ v.proj v.snd) :=
    (Trivial.isInducing_toProd B F').continuous_iff.2 ((FiberBundle.continuous_proj F E).prodMk hΦ)
  rw [chernClass_eq_of_continuousLinearEquiv (E := Trivial B F') (V := V) (V' := V) (Φ := Φ) hΦ' i,
    chernClass_trivial_eq_zero B F' hi]

end TauCeti
