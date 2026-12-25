/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Topology.Zero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.Topology.Algebra.GroupAction.FixedPoints
public import TauCeti.Topology.Algebra.Monoid
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Acyclicity of `Coind_1^G A` in every degree

For a compact group `G` and a discrete module `A` over a topological ring `R`, the coinduced module
`Coind_1^G A = TauCeti.DiscreteCoind G ⊥ A` of the trivial subgroup, the locally constant maps
`G → A` under right translation, has vanishing continuous cohomology in every positive degree:

```text
Hⁿ⁺¹(G, Coind_1^G A) = 0,
```

for Mathlib's canonical `continuousCohomology`. This is the all-degree form of
`TauCeti.ContCohomology.subsingleton_H1_discreteCoind_bot` and
`TauCeti.ContCohomology.subsingleton_H2_discreteCoind_bot`, and it is the input to dimension
shifting in every degree.

The proof does not use Shapiro's lemma. Mathlib computes `Hⁿ(G, X)` as the homology of the
`G`-invariants of the shifted coinduced resolution `C(G, C(G, …, C(G, X)))`, whose differential
is defined recursively by `d (n + 1) F x = F - d n (F x)`. Two observations drive the argument.

* The full, non-invariant, coinduced resolution of *any* representation is contracted by
  evaluation at `1`: `d n (F 1) + (d (n + 1) F) 1 = F`, the single-point case of
  `TopRep.d_sum_apply_add_sum_d_apply` in
  `TauCeti/RepresentationTheory/Homological/ContCohomology/Resolution/Basic.lean`. This is immediate
  from the recursion, but evaluation at `1` is not equivariant, so it does not act on the
  invariants.
* For the coefficients `X = Coind_1^G A`, an invariant element `F` of level `m` of the resolution
  is determined by *evaluation at `1` inside every level*, `x₁ ↦ ⋯ ↦ xₘ ↦ F x₁ ⋯ xₘ 1`, which lands
  in level `m` of the coinduced resolution of `A` with the trivial action (`evalLevel`). The
  inverse spreads a level `Φ` of that resolution back over `G`, as
  `x₁ ↦ ⋯ ↦ xₘ ↦ (y ↦ Φ (y x₁) ⋯ (y xₘ))` (`coindLevel`). Evaluation is a chain map
  (`evalLevel_d`), because the differential is natural in the underlying modules and does not see
  the action.

A cocycle `F` of degree `n + 1` is thus sent by evaluation to a cocycle `Φ` of the resolution of
`A`, which is `d (Φ 1)` by the contraction; spreading `Φ 1` back over `G` gives an invariant
cochain whose differential is the spread of `d (Φ 1) = Φ` (`d_coindLevel_const`), which is `F`.

Compactness of `G` enters in two places. Every level of the resolution is discrete
(`TauCeti.discreteTopology_resolutionX`), which makes `evalLevel` and `coindLevel` continuous, and
`G` is locally compact, which makes evaluation `C(G, Z) × G → Z` continuous and hence lets the
two-variable family `ContinuousMap.compSwapShearMulRight` be curried. Neither total
disconnectedness of `G` nor
any continuity of the action is needed. The coefficient ring `R` is arbitrary: evaluation at `1` is
`R`-linear, and nothing else in the argument depends on the scalars.

## Main definitions

* `TauCeti.ContCohomology.evalLevel`: evaluation at `1` inside every level of the coinduced
  resolution of `Coind_1^G A`.
* `TauCeti.ContCohomology.coindLevel`: spreading a level of the resolution of `A` over `G`, built
  from the family `ContinuousMap.compSwapShearMulRight`, `x ↦ (y ↦ Ψ y (y * x))`.

## Main results

* `TauCeti.ContCohomology.evalLevel_d`: evaluation at `1` is a chain map.
* `TauCeti.ContCohomology.eq_coindLevel_const_evalLevel` and
  `TauCeti.ContCohomology.eq_of_evalLevel_eq`: an invariant element is recovered from, hence
  determined by, its evaluation at `1`.
* `TauCeti.ContCohomology.d_coindLevel_const`: spreading a constant family commutes with the
  differentials.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot`:
  **`Hⁿ⁺¹(G, Coind_1^G A) = 0`** for every `n`, for a compact group `G` and a discrete `R`-module
  `A`; `TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot_int` is its
  `R = ℤ` case for the integral module structure `AddCommGroup.toIntModule` on `Coind_1^G A`, the
  one Mathlib's instance search produces, and for an abelian group `A` without topology.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_subgroup_discreteCoind_bot`: the
  coinduced module `Coind_1^G M` is acyclic on each closed subgroup of a profinite group `G`.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_quotient_fixedPoints_discreteCoind_bot`:
  for a normal subgroup `N` of a compact group `G`, the `N`-invariants of `Coind_1^G M` are acyclic
  for `G ⧸ N`.
* `TauCeti.ContCohomology.coindAcyclic`: the same vanishing in the bundled language,
  `Hⁿ(G, Coind_1^G A)` is a zero object of `TopModuleCat R` for `n > 0` and a smooth discrete
  representation `A` of the trivial subgroup, with `Coind_1^G A = TauCeti.coindTopRep R G ⊥ A`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.7), whose
  proof through the standard resolution is the one written here on Mathlib's coinduced
  resolution. NSW write `Ind` for the coinduced module.
* L. Ribes, P. Zalesskii, *Profinite Groups*, Thm. 6.10.5 and Cor. 6.10.6.
-/

public section

open CategoryTheory TopRep

namespace TauCeti.ContCohomology

universe u v

section General

variable (R : Type*) [Ring R] [TopologicalSpace R]
  (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Type u) [AddCommGroup A] [Module R A] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul R A] [DistribMulAction (⊥ : Subgroup G) A] [SMulCommClass (⊥ : Subgroup G) R A]

/-- The coefficient object `Coind_1^G A` of this file, as a topological representation. -/
local notation "𝒞" => ofDiscreteModule R G (DiscreteCoind G ⊥ A)

/-- `A` with the trivial action of `G`, as a topological representation. -/
local notation "𝒯" => TopRep.of (ContRepresentation.trivial R G A)

/-! ### Evaluation at `1` inside every level -/

/-- **Evaluation at `1` inside every level** of the coinduced resolution of `Coind_1^G A`:
`evalLevel 0 f = f 1` and `evalLevel (m + 1) F x = evalLevel m (F x)`. It lands in the coinduced
resolution of `A` with the trivial action, and it is not `G`-equivariant. -/
noncomputable def evalLevel : (m : ℕ) → (resolutionX 𝒞 m).V →L[R] (resolutionX 𝒯 m).V
  | 0 => ⟨DiscreteCoind.evalLinear (R := R) G ⊥ A, continuous_of_discreteTopology⟩
  | m + 1 => ContinuousLinearMap.compLeftContinuous R G (evalLevel m)

@[simp]
theorem evalLevel_zero_apply (f : DiscreteCoind G ⊥ A) : evalLevel R G A 0 f = f 1 :=
  DiscreteCoind.evalLinear_apply (R := R) f

@[simp]
theorem evalLevel_succ_apply (m : ℕ) (F : (resolutionX 𝒞 (m + 1)).V) (x : G) :
    evalLevel R G A (m + 1) F x = evalLevel R G A m (F x) := (rfl)

/-- **Evaluation at `1` is a chain map** from the coinduced resolution of `Coind_1^G A` to the
coinduced resolution of `A`. -/
@[simp]
theorem evalLevel_d : ∀ (m : ℕ) (F : (resolutionX 𝒞 m).V),
    evalLevel R G A (m + 1) ((d 𝒞 m).hom F) = (d 𝒯 m).hom (evalLevel R G A m F)
  | 0, _ => ContinuousMap.ext fun _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [evalLevel_succ_apply, TopRep.hom_d_succ_apply_apply, map_sub, evalLevel_d m,
      TopRep.hom_d_succ_apply_apply, evalLevel_succ_apply]

/-- In degree zero, an element of `Coind_1^G A` whose translates evaluate at `1` to `Ψ` is `Ψ`
itself. -/
private theorem eq_ofContinuousMap_of_forall_evalLevel_smul (f : DiscreteCoind G ⊥ A) (Ψ : C(G, A))
    (h : ∀ y : G, evalLevel R G A 0 (y • f) = Ψ y) : f = DiscreteCoind.ofContinuousMap G A Ψ :=
  DiscreteCoind.ext fun y => by
    have hy := h y
    rwa [evalLevel_zero_apply, DiscreteCoind.coe_smul, one_mul,
      ← DiscreteCoind.ofContinuousMap_apply G A Ψ y] at hy

/-! ### Spreading a level of the resolution of `A` over `G` -/

/-- **Spreading a level over `G`.** For `Ψ : C(G, C(G, …, C(G, A)))` with `m` inner factors,
`coindLevel m Ψ` is the element `x₁ ↦ ⋯ ↦ xₘ ↦ (y ↦ Ψ y (y x₁) ⋯ (y xₘ))` of level `m` of the
coinduced resolution of `Coind_1^G A`: `coindLevel 0 Ψ` is `Ψ` read as a locally constant map,
and `coindLevel (m + 1) Ψ x = coindLevel m (y ↦ Ψ y (y x))`. On a constant family `Ψ = Φ` it
inverts `evalLevel` on the invariant elements (`eq_coindLevel_const_evalLevel`). -/
noncomputable def coindLevel : (m : ℕ) → C(G, (resolutionX 𝒯 m).V) → (resolutionX 𝒞 m).V
  | 0 => DiscreteCoind.ofContinuousMap G A
  | m + 1 => fun Ψ =>
    (⟨coindLevel m, continuous_of_discreteTopology⟩ :
      C(C(G, (resolutionX 𝒯 m).V), (resolutionX 𝒞 m).V)).comp
        (ContinuousMap.compSwapShearMulRight Ψ)

@[simp]
theorem coindLevel_zero (Ψ : C(G, A)) :
    coindLevel R G A 0 Ψ = DiscreteCoind.ofContinuousMap G A Ψ :=
  (rfl)

@[simp]
theorem coindLevel_succ_apply (m : ℕ) (Ψ : C(G, (resolutionX 𝒯 (m + 1)).V)) (x : G) :
    coindLevel R G A (m + 1) Ψ x = coindLevel R G A m (ContinuousMap.compSwapShearMulRight Ψ x) :=
  (rfl)

/-- Evaluation at `1` recovers the parameter of `coindLevel` at `1`. -/
@[simp]
theorem evalLevel_coindLevel : ∀ (m : ℕ) (Ψ : C(G, (resolutionX 𝒯 m).V)),
    evalLevel R G A m (coindLevel R G A m Ψ) = Ψ 1
  | 0, Ψ =>
    (DiscreteCoind.evalLinear_apply (R := R) _).trans (DiscreteCoind.ofContinuousMap_apply G A Ψ 1)
  | m + 1, Ψ => ContinuousMap.ext fun x => by
    rw [evalLevel_succ_apply, coindLevel_succ_apply, evalLevel_coindLevel m,
      ContinuousMap.compSwapShearMulRight_apply_apply, one_mul]

/-- The action of `G` on the coinduced resolution translates the parameter of `coindLevel`:
`g • coindLevel m Ψ = coindLevel m (y ↦ Ψ (y * g))`. -/
@[simp]
theorem ρ_coindLevel : ∀ (m : ℕ) (g : G) (Ψ : C(G, (resolutionX 𝒯 m).V)),
    (resolutionX 𝒞 m).ρ g (coindLevel R G A m Ψ) =
      coindLevel R G A m (Ψ.comp (ContinuousMap.mulRight g))
  | 0, g, Ψ => DiscreteCoind.smul_ofContinuousMap G A g Ψ
  | m + 1, g, Ψ => ContinuousMap.ext fun x => by
    rw [TopRep.resolutionX_succ_ρ_apply_apply, coindLevel_succ_apply, ρ_coindLevel m,
      coindLevel_succ_apply]
    congr 1
    ext y
    simp [mul_assoc]

/-- **Reconstruction of a level from its translates.** An element `F` of level `m` of the coinduced
resolution of `Coind_1^G A` whose translates `g • F` evaluate at `1` to `Ψ g` is `coindLevel m Ψ`.
-/
theorem eq_coindLevel_of_forall_evalLevel_ρ : ∀ (m : ℕ) (F : (resolutionX 𝒞 m).V)
    (Ψ : C(G, (resolutionX 𝒯 m).V)),
    (∀ y : G, evalLevel R G A m ((resolutionX 𝒞 m).ρ y F) = Ψ y) → F = coindLevel R G A m Ψ
  | 0, F, Ψ, h => eq_ofContinuousMap_of_forall_evalLevel_smul R G A F Ψ h
  | m + 1, F, Ψ, h => ContinuousMap.ext fun x => by
    rw [coindLevel_succ_apply]
    refine eq_coindLevel_of_forall_evalLevel_ρ m (F x) (ContinuousMap.compSwapShearMulRight Ψ x)
      fun y => ?_
    have hy := congrArg (fun Φ : (resolutionX 𝒯 (m + 1)).V => Φ (y * x)) (h y)
    rw [evalLevel_succ_apply, TopRep.resolutionX_succ_ρ_apply_apply, inv_mul_cancel_left] at hy
    rw [ContinuousMap.compSwapShearMulRight_apply_apply]
    exact hy

/-- **An invariant level is recovered from its evaluation at `1`**: an invariant `F` is
`coindLevel m` of the constant family at `evalLevel m F`. -/
theorem eq_coindLevel_const_evalLevel (m : ℕ) (F : (resolutionX 𝒞 m).V)
    (hF : ∀ g : G, (resolutionX 𝒞 m).ρ g F = F) :
    F = coindLevel R G A m (ContinuousMap.const G (evalLevel R G A m F)) :=
  eq_coindLevel_of_forall_evalLevel_ρ R G A m F _ fun y => by rw [hF y]; rfl

/-- Evaluation at `1` is injective on the invariant elements of every level. -/
theorem eq_of_evalLevel_eq (m : ℕ) {F F' : (resolutionX 𝒞 m).V}
    (hF : ∀ g : G, (resolutionX 𝒞 m).ρ g F = F) (hF' : ∀ g : G, (resolutionX 𝒞 m).ρ g F' = F')
    (h : evalLevel R G A m F = evalLevel R G A m F') : F = F' := by
  rw [eq_coindLevel_const_evalLevel R G A m F hF, eq_coindLevel_const_evalLevel R G A m F' hF', h]

/-- The constant family at a level of the resolution of `A` spreads to an invariant element. -/
theorem ρ_coindLevel_const (m : ℕ) (g : G) (Φ : (resolutionX 𝒯 m).V) :
    (resolutionX 𝒞 m).ρ g (coindLevel R G A m (ContinuousMap.const G Φ)) =
      coindLevel R G A m (ContinuousMap.const G Φ) := by
  rw [ρ_coindLevel, ContinuousMap.const_comp]

/-- **Spreading a constant family commutes with the differentials**: the differential of the
coinduced resolution of `Coind_1^G A` carries `coindLevel m` of the constant family at `Φ` to
`coindLevel (m + 1)` of the constant family at `d m Φ`. With `evalLevel_d`, this makes
`coindLevel` on constant families a chain map, inverse to `evalLevel` on the invariant elements. -/
@[simp]
theorem d_coindLevel_const (m : ℕ) (Φ : (resolutionX 𝒯 m).V) :
    (d 𝒞 m).hom (coindLevel R G A m (ContinuousMap.const G Φ)) =
      coindLevel R G A (m + 1) (ContinuousMap.const G ((d 𝒯 m).hom Φ)) := by
  refine (eq_coindLevel_const_evalLevel R G A (m + 1) _ fun g => ?_).trans ?_
  · rw [← TopRep.hom_comm_apply, ρ_coindLevel_const]
  · rw [evalLevel_d, evalLevel_coindLevel, ContinuousMap.const_apply]

/-! ### Acyclicity -/

/-- **`Coind_1^G A` is acyclic in every positive degree.** For a compact group `G` and a discrete
module `A` over a topological ring `R`, the continuous cohomology `Hⁿ⁺¹(G, Coind_1^G A)` of the
locally constant maps `G → A` under right translation vanishes for every `n`. The action of the
trivial subgroup `⊥` on `A` carried by `Coind_1^G A` is arbitrary, for instance the restriction of
an action of `G` on `A`: the equivariance condition it imposes is vacuous, so it does not change the
underlying module of locally constant maps. -/
instance subsingleton_continuousCohomology_discreteCoind_bot (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) 𝒞) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective (homogeneousCochains 𝒞) (n + 1) c
  rw [HomologicalComplex.homologyπ_eq_zero_iff _ _ (CochainComplex.prev_nat_succ n)]
  -- the cocycle, an invariant element of level `n + 2` killed by the differential
  have hF : (d 𝒞 (n + 2)).hom (Subtype.val ((homogeneousCochains 𝒞).iCycles (n + 1) z)) = 0 := by
    have h : ((homogeneousCochains 𝒞).d (n + 1) (n + 2)).hom
        ((homogeneousCochains 𝒞).iCycles (n + 1) z) = 0 :=
      ConcreteCategory.congr_hom ((homogeneousCochains 𝒞).iCycles_d (n + 1) (n + 2)) z
    have h' := congrArg Subtype.val h
    rwa [homogeneousCochains.d_apply, Submodule.coe_zero] at h'
  -- its evaluation is a cocycle of the resolution of `A`, hence the differential of its value at
  -- `1`
  have hΦ : (d 𝒯 (n + 2)).hom
      (evalLevel R G A (n + 2) (Subtype.val ((homogeneousCochains 𝒞).iCycles (n + 1) z))) = 0 := by
    rw [← evalLevel_d, hF, map_zero]
  -- the contraction of the resolution of `A` by evaluation at the single point `1`
  have hΦ' := TopRep.d_sum_apply_add_sum_d_apply 𝒯 (fun _ : Unit => 1) (n + 1)
    (evalLevel R G A (n + 2) (Subtype.val ((homogeneousCochains 𝒞).iCycles (n + 1) z)))
  simp only [Fintype.sum_unique, Fintype.card_unique, one_smul, hΦ, zero_apply,
    add_zero] at hΦ'
  -- spread that value back over `G`: an invariant cochain of degree `n`
  refine ⟨⟨coindLevel R G A (n + 1) (ContinuousMap.const G
    (evalLevel R G A (n + 2) (Subtype.val ((homogeneousCochains 𝒞).iCycles (n + 1) z)) 1)),
    fun g => ρ_coindLevel_const R G A (n + 1) g _⟩, ?_⟩
  -- its differential spreads `d (Φ 1) = Φ` over `G`, which is the invariant cocycle itself
  refine (homogeneousCochains 𝒞).iCycles_injective (n + 1) ?_
  refine (ConcreteCategory.congr_hom ((homogeneousCochains 𝒞).toCycles_i n (n + 1)) _).trans ?_
  refine Subtype.ext ?_
  rw [homogeneousCochains.d_apply, d_coindLevel_const, hΦ']
  exact (eq_coindLevel_const_evalLevel R G A (n + 2) _
    ((homogeneousCochains 𝒞).iCycles (n + 1) z).property).symm

end General

/-! ### The integral module structure -/

section Int

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Type u) [AddCommGroup A] [DistribMulAction (⊥ : Subgroup G) A]

/-- **`Coind_1^G A` is acyclic in every positive degree**, for the integral module structure
`AddCommGroup.toIntModule` on `Coind_1^G A` and an abelian group `A` carrying no topology. This is
`subsingleton_continuousCohomology_discreteCoind_bot` at `R = ℤ`, restated for the module structure
that instance search produces for `Coind_1^G A`, which is the one the long exact sequence of
`TauCeti.ContCohomology.DiscreteShortExact` uses: it is transported from the scalar module structure
of `TauCeti.DiscreteCoind` along the equality of the two `ℤ`-module structures. -/
instance subsingleton_continuousCohomology_discreteCoind_bot_int (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ A))) := by
  -- the resolution of `A` in the general theorem needs `A` discrete
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  convert subsingleton_continuousCohomology_discreteCoind_bot ℤ G A n
  -- the remaining goal compares `AddCommGroup.toIntModule` with the scalar module structure of
  -- `Coind_1^G A`; all `ℤ`-module structures on an abelian group are equal
  exact Subsingleton.elim _ _

end Int

section Retract

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The source of a split monomorphism into a trivial topological module is trivial. -/
private theorem subsingleton_of_comp_eq_id {X Y : TopModuleCat ℤ} (i : X ⟶ Y) (ρ : Y ⟶ X)
    (h : i ≫ ρ = 𝟙 X) [Subsingleton Y] : Subsingleton X := ⟨fun x y ↦ by
  have key (z : X) : ρ.hom (i.hom z) = z := ConcreteCategory.congr_hom h z
  rw [← key x, ← key y, Subsingleton.elim (i.hom x) (i.hom y)]⟩

/-- A discrete `G`-module that is an equivariant retract of the module coinduced from it along the
unit is acyclic. -/
private theorem subsingleton_continuousCohomology_of_retraction {X : Type u} [AddCommGroup X]
    [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    (r : DiscreteCoind G ⊥ X →+ X) (hr : ∀ (g : G) (f : DiscreteCoind G ⊥ X), r (g • f) = g • r f)
    (h : ∀ x : X, r (DiscreteCoind.unit G ⊥ X x) = x) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G X)) := by
  let i := ofDiscreteModuleMap (DiscreteCoind.unit G ⊥ X).toAddMonoidHom.toIntLinearMap
    fun g x ↦ map_smul (DiscreteCoind.unit G ⊥ X) g x
  let ρ := ofDiscreteModuleMap r.toIntLinearMap hr
  have hid : i ≫ ρ = 𝟙 _ := by
    ext x
    exact h x
  have hF : (continuousCohomologyFunctor ℤ G (n + 1)).map i ≫
      (continuousCohomologyFunctor ℤ G (n + 1)).map ρ = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hid, CategoryTheory.Functor.map_id]
  exact subsingleton_of_comp_eq_id (X := continuousCohomology (n + 1) (ofDiscreteModule ℤ G X))
    (Y := continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ X))) _ _ hF

end Retract

section Coinduced

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (M : Type u) [AddCommGroup M] [DistribMulAction (⊥ : Subgroup G) M]

/-- **The coinduced module `Coind_1^G M` is acyclic on each closed subgroup** `U` of a profinite
group `G`. -/
theorem subsingleton_continuousCohomology_subgroup_discreteCoind_bot [TotallyDisconnectedSpace G]
    {U : Subgroup G} (hU : IsClosed (U : Set G)) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ U (DiscreteCoind G ⊥ M))) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  obtain ⟨ν, σ, hν, hσ, hσν, hνu, hσu, -⟩ :=
    TauCeti.exists_continuous_leftCosetFactorization U hU
  let r : DiscreteCoind U ⊥ (DiscreteCoind G ⊥ M) →+ DiscreteCoind G ⊥ M :=
    { toFun := fun F ↦ DiscreteCoind.mk G ⊥ M (fun x ↦ F (ν x) (σ x))
        ((IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ by
          filter_upwards [(F.isLocallyConstant.comp_continuous hν).eventually_eq x,
            ((F (ν x)).isLocallyConstant.comp_continuous hσ).eventually_eq x] with y h₁ h₂
          exact (DFunLike.congr_fun h₁ (σ y)).trans h₂)
        (fun v x ↦ by
          obtain rfl : v = 1 := Subsingleton.elim v 1
          rw [Subgroup.coe_one, one_mul, one_smul])
      map_zero' := DiscreteCoind.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ rfl }
  have hr (F) (x : G) : r F x = F (ν x) (σ x) := rfl
  refine subsingleton_continuousCohomology_of_retraction r (fun u F ↦ ?_) (fun f ↦ ?_) n
  · ext x
    calc r (u • F) x = (u • F) (ν x) (σ x) := hr _ _
      _ = F (ν (x * u)) (σ (x * u)) := by rw [DiscreteCoind.coe_smul, hνu, hσu]
      _ = (u • r F) x := (DiscreteCoind.coe_smul (u : G) (r F) x).symm
  · ext x
    calc r (DiscreteCoind.unit U ⊥ (DiscreteCoind G ⊥ M) f) x
        = DiscreteCoind.unit U ⊥ (DiscreteCoind G ⊥ M) f (ν x) (σ x) := hr _ _
      _ = (((ν x : U) : G) • f) (σ x) := by rw [DiscreteCoind.unit_apply, Subgroup.smul_def]
      _ = f x := by rw [DiscreteCoind.coe_smul, hσν]

/-- **The `N`-invariants of the coinduced module `Coind_1^G M` are acyclic for `G ⧸ N`**, for a
normal subgroup `N` of a compact group `G`. -/
theorem subsingleton_continuousCohomology_quotient_fixedPoints_discreteCoind_bot
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)))) := by
  let r₀ (F : DiscreteCoind (G ⧸ N) ⊥ (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M))) :
      DiscreteCoind G ⊥ M :=
    DiscreteCoind.mk G ⊥ M (fun x ↦ (F (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1)
      ((F.isLocallyConstant.comp_continuous QuotientGroup.continuous_mk).comp
        fun f ↦ (f : DiscreteCoind G ⊥ M) 1)
      (fun v x ↦ by
        obtain rfl : v = 1 := Subsingleton.elim v 1
        rw [Subgroup.coe_one, one_mul, one_smul])
  have hr₀ (F) (x : G) : r₀ F x = (F (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 := rfl
  let r : DiscreteCoind (G ⧸ N) ⊥ (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)) →+
      FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M) :=
    { toFun := fun F ↦ ⟨r₀ F, (FixedPoints.mem_addSubgroup N _ _).2 fun u ↦ by
        ext x
        calc (u • r₀ F) x = r₀ F (x * u) := DiscreteCoind.coe_smul (u : G) (r₀ F) x
          _ = r₀ F x := by rw [hr₀, hr₀, QuotientGroup.mk_mul_of_mem x u.property]⟩
      map_zero' := Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl) }
  refine subsingleton_continuousCohomology_of_retraction r (fun q F ↦ ?_) (fun f ↦ ?_) n
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    refine Eq.trans ?_ (N.fixedPoints_subtype_quotientMk_smul g (r F)).symm
    ext x
    calc r₀ ((QuotientGroup.mk g : G ⧸ N) • F) x
        = (((QuotientGroup.mk g : G ⧸ N) • F) (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 :=
          hr₀ _ _
      _ = r₀ F (x * g) := by rw [DiscreteCoind.coe_smul, hr₀, QuotientGroup.mk_mul]
      _ = (g • r₀ F) x := (DiscreteCoind.coe_smul g (r₀ F) x).symm
  · apply Subtype.ext
    ext x
    have hx := N.fixedPoints_subtype_quotientMk_smul x f
    calc r₀ (DiscreteCoind.unit (G ⧸ N) ⊥ _ f) x
        = (DiscreteCoind.unit (G ⧸ N) ⊥ _ f (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 :=
          hr₀ _ _
      _ = (((QuotientGroup.mk x : G ⧸ N) • f : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)) :
            DiscreteCoind G ⊥ M) 1 := by rw [DiscreteCoind.unit_apply]
      _ = (x • (f : DiscreteCoind G ⊥ M)) 1 := DFunLike.congr_fun hx 1
      _ = (f : DiscreteCoind G ⊥ M) x := by rw [DiscreteCoind.coe_smul, one_mul]

end Coinduced


/-! ### The bundled statement -/

section Bundled

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable (R : Type v) [Ring R] [TopologicalSpace R]
  (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`Coind_1^G A` is acyclic in every positive degree**, in the bundled language: for a smooth
discrete representation `A` of the trivial subgroup, the continuous cohomology
`Hⁿ(G, Coind_1^G A)` of `Coind_1^G A = TauCeti.coindTopRep R G ⊥ A` is a zero object of
`TopModuleCat R` for every `n > 0`. This is
`subsingleton_continuousCohomology_discreteCoind_bot` for the underlying module of `A`, with the
action of the trivial subgroup read off from `A`. -/
theorem coindAcyclic (A : SmoothDiscreteTopRep.{v, u, u} R (⊥ : Subgroup G)) (n : ℕ)
    (hn : 0 < n) :
    Limits.IsZero (continuousCohomology n ((smoothDiscreteι R G).obj (coindTopRep R G ⊥ A))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [ObjectProperty.ι_obj, toSmoothDiscrete_obj_obj]
  exact TopModuleCat.isZero_of_subsingleton _

end Bundled

end TauCeti.ContCohomology
