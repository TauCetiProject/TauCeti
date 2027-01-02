/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Lambda
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.RepresentationRing.FiniteProjective.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.LinearAlgebra.ExteriorPower.Invertible

/-!
# The exterior pre-λ structure on the exact representation ring

Let `A` be a commutative ring and `G` a monoid. The exterior powers of a representation of `G` on a
finitely generated projective `A`-module are again of this form. They satisfy the sum formula

```text
[⋀ⁿ V₂] = ∑ i + j = n, [⋀ⁱ V₁] [⋀ʲ V₃]
```

in the exact representation ring `R_A(G)` for every equivariant short exact sequence
`0 → V₁ → V₂ → V₃ → 0` (`TauCeti.exactRepRing_of_exteriorPower_eq_sum`), so they are the operations
of a pre-λ structure on `R_A(G)`.

The sequence need not split equivariantly, so `⋀ⁿ V₂` need not be a direct sum of the
representations `⋀ⁱ V₁ ⊗ ⋀ʲ V₃`. Instead, it is filtered by the subrepresentations `Fⁱ` spanned by
the wedges with at least `i` factors in `V₁`, and the canonical isomorphisms
`⋀ⁱ V₁ ⊗ ⋀ʲ V₃ ≅ Fⁱ / Fⁱ⁺¹` are equivariant by naturality. The sum formula follows from the exact
sequences

```text
0 → ⋀ⁱ V₁ ⊗ ⋀ʲ V₃ → ⋀ⁿ V₂ / Fⁱ⁺¹ → ⋀ⁿ V₂ / Fⁱ → 0
```

by induction on `i`.

Restriction along a monoid homomorphism, the map `R_A(G) → K₀(A)` that forgets the action, and the
map `K₀(A) → R_A(G)` given by trivial representations commute with the exterior operations.

## Main definitions

* `TauCeti.exactRepRingLambda A G`: the exterior pre-λ structure on `R_A(G)`.
* `TauCeti.exactRepRingResLambdaHom`, `TauCeti.exactRepRingForgetLambdaHom`,
  `TauCeti.exactRepRingTrivialLambdaHom`: restriction, the underlying module and trivial
  representations, as morphisms of pre-λ structures.

## Main results

* `TauCeti.exactRepRing_of_exteriorPower_eq_sum`: the sum formula for an extension.
* `TauCeti.exactRepRingLambda_lambda_of`: `λⁿ [V] = [⋀ⁿ V]`, and `TauCeti.eq_exactRepRingLambda`:
  this characterizes the pre-λ structure.
* `TauCeti.isLine_exactRepRingLambda_of_rankAtStalk_le_one`: the class of a representation of rank
  at most one is a line element.
* `TauCeti.map_exactRepRingEquivOfSubsingleton_exactRepRingLambda`: for a trivial monoid, the
  structure is the exterior pre-λ structure on `K₀(A)`.

## References

* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*,
  Publ. Math. IHÉS 34 (1968), §3.7, for the filtration of the exterior powers of an extension.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, Exercise 4.2.
* C. Kratzer, *λ-structure en K-théorie algébrique*, Comment. Math. Helv. 55 (1980), §2.
-/

public noncomputable section

open CategoryTheory Limits PowerSeries Rep
open scoped TensorProduct

namespace TauCeti

universe u v v'

variable {A : Type u} [CommRing A] {G : Type v} {H : Type v'} [Monoid G] [Monoid H]

/-! ### Exterior powers of an extension -/

section Extension

variable {V₁ V₂ V₃ : Type u}
  [AddCommGroup V₁] [Module A V₁] [AddCommGroup V₂] [Module A V₂] [AddCommGroup V₃] [Module A V₃]
  {ρ₁ : Representation A G V₁} {ρ₂ : Representation A G V₂} {ρ₃ : Representation A G V₃}
  (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)

/-- The action of `G` on the quotient of `⋀ⁿ V₂` by the `i`th step of the extension filtration of
the image of `f : V₁ → V₂`. -/
private def filtrationQuotient (n i : ℕ) :
    Representation A G
      (⋀[A]^n V₂ ⧸ (LinearMap.range f.toLinearMap).exteriorPowerFiltration n i) :=
  (ρ₂.exteriorPower n).quotient _ fun x ↦ by
    rw [Representation.exteriorPower_apply, ← Submodule.map_le_iff_le_comap]
    refine Submodule.map_exteriorPowerFiltration_le _ (ρ₂ x) ?_ n i
    rintro _ ⟨v, rfl⟩
    exact ⟨ρ₁ x v, LinearMap.congr_fun (f.isIntertwining' x) v⟩

/-- The canonical map of the graded pieces, as an intertwining map. -/
private def gradedMap (hfg : Function.Exact f.toLinearMap g.toLinearMap)
    (hg : Function.Surjective g.toLinearMap) (i j : ℕ) :
    ((ρ₁.exteriorPower i).tprod (ρ₃.exteriorPower j)).IntertwiningMap
      (filtrationQuotient f (i + j) (i + 1)) where
  toLinearMap := hfg.exteriorPowerGradedMap hg i j
  isIntertwining' x := by
    simpa only [filtrationQuotient, Representation.quotient_apply, Representation.tprod_apply,
      Representation.exteriorPower_apply] using (hfg.mapQ_comp_exteriorPowerGradedMap hg hfg hg
        (f.isIntertwining' x).symm (g.isIntertwining' x) i j).symm

/-- The projection between the quotients by two consecutive steps of the filtration. -/
private def quotientMap (n i : ℕ) :
    (filtrationQuotient f n (i + 1)).IntertwiningMap (filtrationQuotient f n i) where
  toLinearMap := Submodule.factor (Submodule.exteriorPowerFiltration_antitone _ n i.le_succ)
  isIntertwining' x := by ext; rfl

variable [Module.Finite A V₁] [Module.Projective A V₁] [Module.Finite A V₂] [Module.Projective A V₂]
  [Module.Finite A V₃] [Module.Projective A V₃]

omit [Module.Projective A V₂] in
/-- The quotient of `⋀ⁿ V₂` by the `i`th step of the extension filtration is projective, and its
class is the sum of the classes of the first `i` graded pieces. -/
private theorem exists_projective_of_filtrationQuotient_eq_sum (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (n i : ℕ) (hi : i ≤ n + 1) :
    ∃ _ : Module.Projective A
        (⋀[A]^n V₂ ⧸ (LinearMap.range f.toLinearMap).exteriorPowerFiltration n i),
      (ExactK0.of (finiteProjective (filtrationQuotient f n i)) : exactRepRing A G) =
        ∑ a ∈ Finset.range i, ExactK0.of (finiteProjective (ρ₁.exteriorPower a)) *
          ExactK0.of (finiteProjective (ρ₃.exteriorPower (n - a))) := by
  induction i with
  | zero =>
    have : Subsingleton (⋀[A]^n V₂ ⧸ (LinearMap.range f.toLinearMap).exteriorPowerFiltration n 0) :=
      Submodule.Quotient.subsingleton_iff.2 (Submodule.exteriorPowerFiltration_zero _ n)
    refine ⟨inferInstance, ?_⟩
    exact ExactK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
      (isFiniteProjective A G).ι _ ((Rep.isZero_iff _).2 this))
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
    obtain ⟨_, h⟩ := ih (by omega)
    have hinj : Function.Injective (gradedMap f g hfg hg i j).toLinearMap :=
      hfg.exteriorPowerGradedMap_injective (f := f.toLinearMap) (g := g.toLinearMap) hf hg i j
    have hexact : Function.Exact (gradedMap f g hfg hg i j).toLinearMap
        (quotientMap f (i + j) i).toLinearMap := by
      rw [LinearMap.exact_iff, gradedMap, hfg.range_exteriorPowerGradedMap]
      simp [quotientMap, Submodule.factor, Submodule.ker_mapQ]
    have hsurj : Function.Surjective (quotientMap f (i + j) i) :=
      Submodule.factor_surjective (Submodule.exteriorPowerFiltration_antitone _ _ i.le_succ)
    have : Module.Projective A (⋀[A]^(i + j) V₂ ⧸
        (LinearMap.range f.toLinearMap).exteriorPowerFiltration (i + j) (i + 1)) :=
      .of_exact (N := ⋀[A]^i V₁ ⊗[A] ⋀[A]^j V₃) hinj hsurj hexact
    refine ⟨this, ?_⟩
    rw [Finset.sum_range_succ, ← h, Nat.add_sub_cancel_left, ← exactRepRing_of_tprod,
      add_comm (ExactK0.of _)]
    exact exactRepRing_of_eq_add _ _ hinj hexact hsurj

/-- **The sum formula for the exterior powers of an extension**: for a short exact sequence
`0 → V₁ → V₂ → V₃ → 0` of representations on finitely generated projective modules,
`[⋀ⁿ V₂] = ∑ i + j = n, [⋀ⁱ V₁] [⋀ʲ V₃]`. No equivariant splitting is assumed. -/
theorem exactRepRing_of_exteriorPower_eq_sum (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (n : ℕ) :
    (ExactK0.of (finiteProjective (ρ₂.exteriorPower n)) : exactRepRing A G) =
      ∑ p ∈ Finset.antidiagonal n, ExactK0.of (finiteProjective (ρ₁.exteriorPower p.1)) *
        ExactK0.of (finiteProjective (ρ₃.exteriorPower p.2)) := by
  obtain ⟨_, h⟩ := exists_projective_of_filtrationQuotient_eq_sum f g hf hfg hg n _ le_rfl
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h]
  exact exactRepRing_of_congr (.mk
    (Submodule.quotEquivOfEqBot _
      (Submodule.exteriorPowerFiltration_eq_bot_of_lt _ n.lt_succ_self)).symm
    fun x ↦ by ext; rfl)

end Extension

/-! ### The exterior pre-λ structure -/

variable (A G) in
/-- **The exterior pre-λ structure on the exact representation ring**: `λⁿ [V] = [⋀ⁿ V]` on the
class of a representation `V`, extended to virtual classes by `λ_t (x + y) = λ_t x λ_t y`. -/
def exactRepRingLambda : PreLambdaStructure (exactRepRing A G) :=
  ExactK0.preLambda (fun n V ↦ ExactK0.of (finiteProjective (V.obj.ρ.exteriorPower n)))
    (fun V ↦ (exactRepRing_of_congr V.obj.ρ.exteriorPowerZeroEquiv).trans exactRepRing_of_trivial)
    (fun V ↦ exactRepRing_of_congr (ρ₂ := V.obj.ρ) V.obj.ρ.exteriorPowerOneEquiv)
    (fun n S hS ↦ by
      obtain ⟨hf, hfg, hg⟩ := finiteProjectiveExactStructure_conflation_iff_exact.1 hS
      exact exactRepRing_of_exteriorPower_eq_sum S.f.hom.hom S.g.hom.hom hf hfg hg n)

/-- The exterior operations on the class of a representation are the classes of its exterior
powers. -/
@[simp]
theorem exactRepRingLambda_lambda_of (n : ℕ) (V : (isFiniteProjective A G).FullSubcategory) :
    (exactRepRingLambda A G).lambda n (ExactK0.of V) =
      ExactK0.of (finiteProjective (V.obj.ρ.exteriorPower n)) :=
  ExactK0.preLambda_lambda_of _ _ _ _ n V

/-- The exterior pre-λ structure is the only pre-λ structure on the exact representation ring whose
operations on the class of every representation are the classes of its exterior powers. -/
theorem eq_exactRepRingLambda {Λ : PreLambdaStructure (exactRepRing A G)}
    (h : ∀ n (V : (isFiniteProjective A G).FullSubcategory), Λ.lambda n (ExactK0.of V) =
      ExactK0.of (finiteProjective (V.obj.ρ.exteriorPower n))) :
    Λ = exactRepRingLambda A G :=
  ExactK0.eq_preLambda _ _ _ _ h

/-- The exterior operations vanish above the rank: `λⁿ [V] = 0` when `n` exceeds the rank of the
underlying module of `V` at every prime. -/
theorem exactRepRingLambda_lambda_of_eq_zero_of_rankAtStalk_lt {n : ℕ}
    {V : (isFiniteProjective A G).FullSubcategory}
    (hn : ∀ p, Module.rankAtStalk (R := A) V.obj p < n) :
    (exactRepRingLambda A G).lambda n (ExactK0.of V) = 0 := by
  have := _root_.exteriorPower.subsingleton_of_rankAtStalk_lt hn
  rw [exactRepRingLambda_lambda_of]
  exact ExactK0.of_eq_zero_of_isZero (IsZero.of_full_of_faithful_of_isZero
    (isFiniteProjective A G).ι _ ((Rep.isZero_iff _).2 this))

/-- The class of a representation of rank at most one at every prime is a line element:
`λ_t [V] = 1 + [V] t`. -/
theorem isLine_exactRepRingLambda_of_rankAtStalk_le_one
    {V : (isFiniteProjective A G).FullSubcategory}
    (h : ∀ p, Module.rankAtStalk (R := A) V.obj p ≤ 1) :
    (exactRepRingLambda A G).IsLine (ExactK0.of V) :=
  (PreLambdaStructure.isLine_iff _).2 fun _ hn ↦
    exactRepRingLambda_lambda_of_eq_zero_of_rankAtStalk_lt fun p ↦ (h p).trans_lt hn

variable (A G) in
/-- `1 = [A]` is a line element of the exterior structure: `λ_t 1 = 1 + t`. -/
@[simp]
theorem isLine_exactRepRingLambda_one : (exactRepRingLambda A G).IsLine 1 := by
  rw [← exactRepRing_of_trivial]
  refine isLine_exactRepRingLambda_of_rankAtStalk_le_one fun p ↦ ?_
  have := p.nontrivial
  exact (congrFun Module.rankAtStalk_self p).le

/-! ### Morphisms of pre-λ structures -/

variable (A) in
/-- **Restriction along a monoid homomorphism is a morphism of exterior pre-λ structures.** -/
def exactRepRingResLambdaHom (φ : G →* H) :
    PreLambdaHom (exactRepRingLambda A H) (exactRepRingLambda A G) :=
  .ofClosure (exactRepRingRes A φ) ExactK0.closure_range_of <| by
    rintro _ ⟨V, rfl⟩
    ext n
    simp

@[simp]
theorem coe_exactRepRingResLambdaHom (φ : G →* H) :
    ⇑(exactRepRingResLambdaHom A φ) = exactRepRingRes A φ :=
  PreLambdaHom.coe_ofClosure _ _ _

variable (A G) in
/-- **Forgetting the action is a morphism of exterior pre-λ structures** `R_A(G) → K₀(A)`. -/
def exactRepRingForgetLambdaHom :
    PreLambdaHom (exactRepRingLambda A G) (FiniteProjectiveModules.exteriorLambda A) :=
  .ofClosure (exactRepRingForget A G) ExactK0.closure_range_of <| by
    rintro _ ⟨V, rfl⟩
    ext n
    simp
    rfl

@[simp]
theorem coe_exactRepRingForgetLambdaHom :
    ⇑(exactRepRingForgetLambdaHom A G) = exactRepRingForget A G :=
  PreLambdaHom.coe_ofClosure _ _ _

variable (A G) in
/-- **Trivial representations give a morphism of exterior pre-λ structures** `K₀(A) → R_A(G)`. -/
def exactRepRingTrivialLambdaHom :
    PreLambdaHom (FiniteProjectiveModules.exteriorLambda A) (exactRepRingLambda A G) :=
  .ofClosure (exactRepRingTrivial A G) SplitK0.closure_range_of <| by
    rintro _ ⟨P, rfl⟩
    ext n
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, exactRepRingTrivial_of,
      FiniteProjectiveModules.exteriorLambda_lambda_of, exactRepRingLambda_lambda_of]
    exact exactRepRing_of_congr (.mk (.refl A _) fun g ↦ by
      rw [Representation.isTrivial_def, Representation.exteriorPower_apply,
        Representation.isTrivial_def, _root_.exteriorPower.map_id]; rfl)

@[simp]
theorem coe_exactRepRingTrivialLambdaHom :
    ⇑(exactRepRingTrivialLambdaHom A G) = exactRepRingTrivial A G :=
  PreLambdaHom.coe_ofClosure _ _ _

/-- `K₀(A)` is a retract of `R_A(G)`, as morphisms of pre-λ structures. -/
theorem exactRepRingForgetLambdaHom_comp_exactRepRingTrivialLambdaHom :
    (exactRepRingForgetLambdaHom A G).comp (exactRepRingTrivialLambdaHom A G) = .id _ :=
  PreLambdaHom.ext fun x ↦ by simp

/-- For a trivial monoid `G`, the isomorphism `R_A(G) ≃ K₀(A)` carries the exterior structure to the
exterior structure. -/
theorem map_exactRepRingEquivOfSubsingleton_exactRepRingLambda [Subsingleton G] :
    (exactRepRingLambda A G).map (exactRepRingEquivOfSubsingleton A G) =
      FiniteProjectiveModules.exteriorLambda A := by
  ext n x
  have h := (exactRepRingForgetLambdaHom A G).map_lambda n (exactRepRingTrivial A G x)
  rw [coe_exactRepRingForgetLambdaHom, exactRepRingForget_exactRepRingTrivial] at h
  simpa using h

end TauCeti
