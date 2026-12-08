/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.RingTheory.PolylogLieCoalgebra.Relations

/-!
# The weight-three presentation `L₃(F)`

Goncharov and Rudenko define the weight-three part `L₃(F)` of their polylogarithmic Lie coalgebra
of a field `F` by generators and relations. The generators are the single symbols `S₃(x)` and the
double symbols `D₂₁(x, y)` for `x, y ∈ Fˣ`, the raw symbols `TauCeti.RawPolylogSymbols.single` and
`TauCeti.RawPolylogSymbols.double`. The relations are

* the symmetry `D₂₁(x, y) = D₂₁(y, x)`;
* for every six pairwise distinct points `x₁, …, x₆` of `ℙ¹(F)`, the relation
  ```text
  Q₃(x₁,…,x₆) = Cyc₆( D₂₁(s(x₁,x₂,x₃,x₄), s(x₄,x₅,x₆,x₁)) − S₃(s(x₁,x₂,x₄,x₅))
                      + 2·S₃(s(x₁,x₃,x₄,x₅)) ) − 4·S₃(Z(x₁,…,x₆)),
  ```
  where `Cyc₆` is the full sum over the six cyclic rotations of the points,
  `s(a, b, c, d) = (a − b)(c − d) / ((a − d)(c − b))` and
  `Z(x₁,…,x₆) = −(x₁ − x₂)(x₃ − x₄)(x₅ − x₆) / ((x₂ − x₃)(x₄ − x₅)(x₆ − x₁))`;
* every specialization of these relations along a one-parameter family over `F(t)`, iterated.

The points are points of the projective line `ℙ F (Fin 2 → F)`, so a point at infinity is
allowed, and `s` and `Z` are evaluated in homogeneous coordinates. In terms of
`Projectivization.crossRatio`, which is normalized by `crossRatio 0 ∞ 1 x = x`, the function `s`
is `s(a, b, c, d) = crossRatio c a b d` (for finite points by
`Projectivization.crossRatio_mk_one`), and `Z(x₁,…,x₆) = s(x₁,x₂,x₃,x₄) · s(x₁,x₄,x₅,x₆)`.
For pairwise distinct points all these values are nonzero, and the symbols
`TauCeti.RawPolylogSymbols.single₀` and `TauCeti.RawPolylogSymbols.double₀` of nonzero arguments
are the generators.

The relations, closed under specialization, are
`TauCeti.RawPolylogSymbols.specializedRelations` of the generating set
`TauCeti.RawPolylogSymbols.weightThreeGenerators` in weight three, and `L₃(F)` is the quotient
`TauCeti.PolylogWeightThree F`. A linear map out of `Raw(F)` descends to `L₃(F)` exactly when it
kills every relation, the `t`-adic specialization descends to a map `L₃(F(t)) → L₃(F)`, and field
embeddings induce maps of the quotients.

## Main definitions

* `TauCeti.RawPolylogSymbols.weightThreeGenericRelation x`: the relation `Q₃` of a configuration
  `x` of six points of the projective line.
* `TauCeti.RawPolylogSymbols.weightThreeGenerators F`: the symmetry relations and the relations
  `Q₃` of configurations of six pairwise distinct points.
* `TauCeti.PolylogWeightThree F`: the quotient `L₃(F)`, with the classes
  `TauCeti.PolylogWeightThree.single x` of `S₃(x)` and `TauCeti.PolylogWeightThree.double x y` of
  `D₂₁(x, y)`.
* `TauCeti.PolylogWeightThree.lift`: the descent of a linear map killing every relation.
* `TauCeti.PolylogWeightThree.specialization`: the specialization `L₃(F(t)) → L₃(F)`.
* `TauCeti.PolylogWeightThree.map`: the map `L₃(F) → L₃(K)` induced by a field embedding.

## Main results

* `TauCeti.PolylogWeightThree.double_comm`: `D₂₁(x, y) = D₂₁(y, x)` in `L₃(F)`.
* `TauCeti.PolylogWeightThree.mk_weightThreeGenericRelation`: `Q₃` vanishes in `L₃(F)`.
* `TauCeti.PolylogWeightThree.exists_comp_mk_eq_iff`: a linear map out of `Raw(F)` factors
  through `L₃(F)` exactly when it kills every relation, and then uniquely
  (`TauCeti.PolylogWeightThree.hom_ext`).
* `TauCeti.RawPolylogSymbols.map_mem_weightThreeRelations`: field embeddings preserve the
  relations, specializations included.

## References

* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.2, Definition 1.10 and relation (28).
-/

public section

noncomputable section

universe u

open Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace RawPolylogSymbols

section Generic

variable {F K : Type*} [Field F] [Field K]

/-- The summand of the cyclic sum in the relation `Q₃` of six points `x 0, …, x 5` of the
projective line: `D₂₁(s₀₁₂₃, s₃₄₅₀) − S₃(s₀₁₃₄) + 2 S₃(s₀₂₃₄)`, where
`s_abcd = s(x a, x b, x c, x d) = Projectivization.crossRatio (x c) (x a) (x b) (x d)`. -/
def weightThreeCyclicTerm (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
      (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
    single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
    (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4))

/-- The weight-three **generic relation** `Q₃` of six points `x 0, …, x 5` of the projective line:
the sum of `TauCeti.RawPolylogSymbols.weightThreeCyclicTerm` over the six cyclic rotations of the
points, minus `4 S₃(Z)`, where `Z = s(x 0, x 1, x 2, x 3) · s(x 0, x 3, x 4, x 5)` is the six-point
function. -/
def weightThreeGenericRelation (x : Fin 6 → ℙ F (Fin 2 → F)) : RawPolylogSymbols F :=
  ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
    (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
      Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5))

theorem weightThreeCyclicTerm_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeCyclicTerm x =
      double₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3))
          (Projectivization.crossRatio (x 5) (x 3) (x 4) (x 0)) -
        single₀ (Projectivization.crossRatio (x 3) (x 0) (x 1) (x 4)) +
        (2 : ℚ) • single₀ (Projectivization.crossRatio (x 3) (x 0) (x 2) (x 4)) :=
  (rfl)

theorem weightThreeGenericRelation_def (x : Fin 6 → ℙ F (Fin 2 → F)) :
    weightThreeGenericRelation x =
      ∑ k : Fin 6, weightThreeCyclicTerm (fun i ↦ x (i + k)) -
        (4 : ℚ) • single₀ (Projectivization.crossRatio (x 2) (x 0) (x 1) (x 3) *
          Projectivization.crossRatio (x 4) (x 0) (x 3) (x 5)) :=
  (rfl)

/-- A field embedding carries the cyclic summand of `Q₃` of six points to the cyclic summand of
their images. -/
theorem map_weightThreeCyclicTerm (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeCyclicTerm x) = weightThreeCyclicTerm (f.mapProjective ∘ x) := by
  simp [weightThreeCyclicTerm, map_single₀ (f := (f : F →* K)) fun _ ↦ by simp,
    map_double₀ (f := (f : F →* K)) fun _ ↦ by simp]

/-- A field embedding carries the relation `Q₃` of six points to the relation `Q₃` of their
images. -/
theorem map_weightThreeGenericRelation (f : F →+* K) (x : Fin 6 → ℙ F (Fin 2 → F)) :
    map (f : F →* K) (weightThreeGenericRelation x) =
      weightThreeGenericRelation (f.mapProjective ∘ x) := by
  simp only [weightThreeGenericRelation, map_sub, map_sum, map_smul, map_weightThreeCyclicTerm,
    map_single₀ (f := (f : F →* K)) fun _ ↦ by simp]
  simp [Function.comp_def]

end Generic

variable {F K : Type u} [Field F] [Field K]

variable (F) in
/-- The generating relations of `L₃(F)`: the symmetry relations `D₂₁(x, y) − D₂₁(y, x)` and the
relations `Q₃` of configurations of six pairwise distinct points of the projective line. -/
def weightThreeGenerators : Set (RawPolylogSymbols F) :=
  {r | (∃ x y : Fˣ, double x y - double y x = r) ∨
    ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r}

theorem mem_weightThreeGenerators_iff {r : RawPolylogSymbols F} :
    r ∈ weightThreeGenerators F ↔ (∃ x y : Fˣ, double x y - double y x = r) ∨
      ∃ p : Fin 6 → ℙ F (Fin 2 → F), Injective p ∧ weightThreeGenericRelation p = r :=
  Iff.rfl

theorem double_sub_double_mem_weightThreeGenerators (x y : Fˣ) :
    double x y - double y x ∈ weightThreeGenerators F :=
  .inl ⟨x, y, rfl⟩

theorem weightThreeGenericRelation_mem_weightThreeGenerators {p : Fin 6 → ℙ F (Fin 2 → F)}
    (hp : Injective p) : weightThreeGenericRelation p ∈ weightThreeGenerators F :=
  .inr ⟨p, hp, rfl⟩

/-- **Field embeddings preserve the weight-three relations**, specializations included. -/
theorem map_mem_weightThreeRelations (f : F →+* K) {r : RawPolylogSymbols F}
    (hr : r ∈ specializedRelations .three weightThreeGenerators F) :
    map (f : F →* K) r ∈ specializedRelations .three weightThreeGenerators K := by
  refine specializedRelations_le_comap_map (fun g r hr ↦ subset_specializedRelations ?_) f hr
  obtain ⟨x, y, rfl⟩ | ⟨p, hp, rfl⟩ := hr
  · simpa using double_sub_double_mem_weightThreeGenerators (Units.map g.toMonoidHom x)
      (Units.map g.toMonoidHom y)
  · rw [map_weightThreeGenericRelation g p]
    exact weightThreeGenericRelation_mem_weightThreeGenerators
      (g.mapProjective_injective.comp hp)

end RawPolylogSymbols

open RawPolylogSymbols

variable (F : Type u) [Field F]

/-- The **weight-three polylogarithmic group** `L₃(F)` of Goncharov and Rudenko: the raw symbol
module modulo the symmetry of double symbols, the relations `Q₃` of configurations of six distinct
points of the projective line, and all their iterated specializations. -/
def PolylogWeightThree : Type u :=
  RawPolylogSymbols F ⧸ specializedRelations .three weightThreeGenerators F

namespace PolylogWeightThree

instance : AddCommGroup (PolylogWeightThree F) :=
  inferInstanceAs
    (AddCommGroup (RawPolylogSymbols F ⧸ specializedRelations .three weightThreeGenerators F))

instance : Module ℚ (PolylogWeightThree F) :=
  inferInstanceAs
    (Module ℚ (RawPolylogSymbols F ⧸ specializedRelations .three weightThreeGenerators F))

/-- The quotient map `Raw(F) → L₃(F)`. -/
def mk : RawPolylogSymbols F →ₗ[ℚ] PolylogWeightThree F :=
  (specializedRelations .three weightThreeGenerators F).mkQ

variable {F} {K L : Type u} [Field K] [Field L]

theorem mk_surjective : Surjective (mk F) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero_iff {r : RawPolylogSymbols F} :
    mk F r = 0 ↔ r ∈ specializedRelations .three weightThreeGenerators F :=
  Submodule.Quotient.mk_eq_zero _

theorem ker_mk : LinearMap.ker (mk F) = specializedRelations .three weightThreeGenerators F :=
  Submodule.ker_mkQ _

/-- Every relation, specializations included, vanishes in `L₃(F)`. -/
theorem mk_eq_zero_of_isSpecializedRelation {r : RawPolylogSymbols F}
    (hr : IsSpecializedRelation .three weightThreeGenerators r) : mk F r = 0 :=
  mk_eq_zero_iff.mpr hr.mem_specializedRelations

/-- The class `S₃(x)` of the single symbol of `x`. -/
def single (x : Fˣ) : PolylogWeightThree F :=
  mk F (RawPolylogSymbols.single x)

/-- The class `D₂₁(x, y)` of the double symbol of `x` and `y`. -/
def double (x y : Fˣ) : PolylogWeightThree F :=
  mk F (RawPolylogSymbols.double x y)

@[simp]
theorem mk_single (x : Fˣ) : mk F (RawPolylogSymbols.single x) = single x :=
  (rfl)

@[simp]
theorem mk_double (x y : Fˣ) : mk F (RawPolylogSymbols.double x y) = double x y :=
  (rfl)

/-- The double symbol is symmetric in `L₃(F)`. -/
theorem double_comm (x y : Fˣ) : (double x y : PolylogWeightThree F) = double y x := by
  rw [← sub_eq_zero, ← mk_double, ← mk_double, ← map_sub]
  exact mk_eq_zero_of_isSpecializedRelation
    (.of (double_sub_double_mem_weightThreeGenerators x y))

/-- The relation `Q₃` of six pairwise distinct points of the projective line vanishes in
`L₃(F)`. -/
@[simp]
theorem mk_weightThreeGenericRelation {p : Fin 6 → ℙ F (Fin 2 → F)} (hp : Injective p) :
    mk F (weightThreeGenericRelation p) = 0 :=
  mk_eq_zero_of_isSpecializedRelation
    (.of (weightThreeGenericRelation_mem_weightThreeGenerators hp))

/-- Two linear maps out of `L₃(F)` agree when they agree on the classes of all single and double
symbols. -/
@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {φ ψ : PolylogWeightThree F →ₗ[ℚ] M} (h₁ : ∀ x, φ (single x) = ψ (single x))
    (h₂ : ∀ x y, φ (double x y) = ψ (double x y)) : φ = ψ :=
  Submodule.linearMap_qext _ (RawPolylogSymbols.hom_ext h₁ h₂)

section Lift

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The linear map `L₃(F) → M` induced by a linear map `Raw(F) → M` that kills every relation,
specializations included. -/
def lift (φ : RawPolylogSymbols F →ₗ[ℚ] M)
    (hφ : ∀ r, IsSpecializedRelation .three weightThreeGenerators r → φ r = 0) :
    PolylogWeightThree F →ₗ[ℚ] M :=
  (specializedRelations .three weightThreeGenerators F).liftQ φ <| by
    rw [specializedRelations_def]
    exact Submodule.span_le.mpr fun r hr ↦ hφ r hr

variable (φ : RawPolylogSymbols F →ₗ[ℚ] M)
  (hφ : ∀ r, IsSpecializedRelation .three weightThreeGenerators r → φ r = 0)

@[simp]
theorem lift_mk (r : RawPolylogSymbols F) : lift φ hφ (mk F r) = φ r :=
  (rfl)

@[simp]
theorem lift_comp_mk : lift φ hφ ∘ₗ mk F = φ :=
  LinearMap.ext (lift_mk φ hφ)

@[simp]
theorem lift_single (x : Fˣ) : lift φ hφ (single x) = φ (RawPolylogSymbols.single x) :=
  (rfl)

@[simp]
theorem lift_double (x y : Fˣ) : lift φ hφ (double x y) = φ (RawPolylogSymbols.double x y) :=
  (rfl)

/-- A linear map out of `Raw(F)` factors through `L₃(F)` exactly when it kills every relation,
specializations included. The factorization is unique by `TauCeti.PolylogWeightThree.hom_ext`. -/
theorem exists_comp_mk_eq_iff {φ : RawPolylogSymbols F →ₗ[ℚ] M} :
    (∃ ψ : PolylogWeightThree F →ₗ[ℚ] M, ψ ∘ₗ mk F = φ) ↔
      ∀ r, IsSpecializedRelation .three weightThreeGenerators r → φ r = 0 := by
  refine ⟨?_, fun hφ ↦ ⟨lift φ hφ, lift_comp_mk φ hφ⟩⟩
  rintro ⟨ψ, rfl⟩ r hr
  simp [mk_eq_zero_of_isSpecializedRelation hr]

end Lift

/-- The `t`-adic specialization `L₃(F(t)) → L₃(F)`, induced by
`TauCeti.RawPolylogSymbols.specialization` in weight three. -/
def specialization : PolylogWeightThree (RatFunc F) →ₗ[ℚ] PolylogWeightThree F :=
  (specializedRelations .three weightThreeGenerators (RatFunc F)).mapQ _
    (RawPolylogSymbols.specialization .three)
    (Submodule.map_le_iff_le_comap.mp map_specialization_specializedRelations_le)

@[simp]
theorem specialization_mk (r : RawPolylogSymbols (RatFunc F)) :
    specialization (mk (RatFunc F) r) = mk F (RawPolylogSymbols.specialization .three r) :=
  (rfl)

/-- The linear map `L₃(F) → L₃(K)` induced by a field embedding `f : F →+* K`, applying `f` to the
arguments of every symbol. -/
def map (f : F →+* K) : PolylogWeightThree F →ₗ[ℚ] PolylogWeightThree K :=
  (specializedRelations .three weightThreeGenerators F).mapQ _ (RawPolylogSymbols.map (f : F →* K))
    fun _ hr ↦ map_mem_weightThreeRelations f hr

@[simp]
theorem map_mk (f : F →+* K) (r : RawPolylogSymbols F) :
    map f (mk F r) = mk K (RawPolylogSymbols.map (f : F →* K) r) :=
  (rfl)

@[simp]
theorem map_single (f : F →+* K) (x : Fˣ) :
    map f (single x) = single (Units.map (f : F →* K) x) := by
  rw [← mk_single, map_mk, RawPolylogSymbols.map_single, mk_single]

@[simp]
theorem map_double (f : F →+* K) (x y : Fˣ) :
    map f (double x y) = double (Units.map (f : F →* K) x) (Units.map (f : F →* K) y) := by
  rw [← mk_double, map_mk, RawPolylogSymbols.map_double, mk_double]

@[simp]
theorem map_id : map (RingHom.id F) = LinearMap.id := by
  ext <;> simp

theorem map_comp (g : K →+* L) (f : F →+* K) : map (g.comp f) = map g ∘ₗ map f := by
  have h (x : Fˣ) : Units.map (g.comp f : F →* L) x = Units.map (g : K →* L) (Units.map f x) :=
    Units.ext (by simp)
  ext <;> simp [h]

end PolylogWeightThree

end TauCeti
