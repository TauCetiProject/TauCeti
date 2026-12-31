/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology

/-!
# The coinduced resolution functor, pointwise formulas, and homogeneous cocycle classes

Mathlib computes the continuous cohomology of a topological representation `X` from the coinduced
resolution `TopRep.resolutionX X n`, the iterated function space `C(G, C(G, …, C(G, X)))`, whose
differential `TopRep.d` is defined recursively by `d (n + 1) F x = F - d n (F x)`. This file
records the pointwise formulas that the recursion gives for the action and for the differential on
a successor level, and their consequence that evaluation at any point `x : G` contracts the
resolution: `d n (F x) + (d (n + 1) F) x = F`, summed over finitely many points. Evaluation at a
point is not `G`-equivariant, so the contraction does not descend to the invariants, which are the
homogeneous cochains; it is nevertheless what drives the acyclicity of coinduced modules, and a sum
of such contractions over suitably chosen points can descend.

In degree zero, the cocycle equation says that a homogeneous cochain is constant. The formula
`TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero` records that the cochain is the constant
resolution element at its value at `1`.

A homogeneous cochain killed by the differential has a class in continuous cohomology,
`TopRep.cochainClass`. Constructions given by a cochain formula reach continuous cohomology through
it, and two such cocycles have the same class exactly when they differ by a homogeneous coboundary.

## Main definitions

* `TopRep.resolutionFunctor`: a fixed degree of the coinduced resolution, as a functor.
* `TopRep.cochainClass`: the class in `continuousCohomology n X` of a homogeneous `n`-cochain whose
  differential vanishes.

## Main results

* `TopRep.resolutionX_succ_ρ_apply_apply` and `TopRep.hom_d_succ_apply_apply`: the action and
  the differential on a successor level of the resolution, at a point.
* `TopRep.d_sum_apply_add_sum_d_apply`: evaluation at finitely many points, summed, contracts the
  coinduced resolution up to the number of points.
* `TopRep.eq_hom_d_apply_one_of_hom_d_succ_eq_zero` and `TopRep.exact_hom_d`: the coinduced
  resolution is exact, and an element that the differential kills is the differential of its value
  at `1`.
* `TopRep.resolutionX_add_self_eq_zero`: the resolution of coefficients that are their own
  additive inverses has the same property.
* `TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero`: a homogeneous zero-cocycle is
  constant.
* `TopRep.homogeneousCochains.zero_apply_eq_ρ_apply_one`: a homogeneous zero-cochain is
  determined by its value at `1`: `a g = g • a 1`.
* `TopRep.homogeneousCochains.apply_eq_ρ_apply_one`: a homogeneous one-cochain is determined by
  its values at `(1, g)`: `a g₀ g₁ = g₀ • a 1 (g₀⁻¹ * g₁)`.
* `TopRep.homogeneousCochains.d_zero_apply`: the differential of a homogeneous zero-cochain,
  evaluated, is `(d a) g₀ g₁ = a g₁ - a g₀`.
* `TopRep.homogeneousCochains.d_one_apply`: the differential of a homogeneous one-cochain,
  evaluated, is `(d a) g₀ g₁ g₂ = a g₁ g₂ - (a g₀ g₂ - a g₀ g₁)`; so a one-cocycle satisfies
  `a g₀ g₂ = a g₀ g₁ + a g₁ g₂` (`TopRep.homogeneousCochains.apply_eq_add_of_d_eq_zero`).
* `TopRep.homogeneousCochains.d_two_apply`: the differential of a homogeneous two-cochain,
  evaluated, is `(d a) g₀ g₁ g₂ g₃ = a g₁ g₂ g₃ - (a g₀ g₂ g₃ - (a g₀ g₁ g₃ - a g₀ g₁ g₂))`.
* `TopRep.eval_iCycles_eqToHom`: reading a cocycle transported along an equality of coefficient
  objects is the `cast` of reading the untransported cocycle.
* `TopRep.eqToHom_π_eq_cochainClass`: the transport of a class along an equality of coefficient
  objects is the class of the transported cocycle.
* `TopRep.cochainClass_add`, `TopRep.cochainClass_zero` and `TopRep.cochainClass_smul`: the class
  map is linear.
* `TopRep.cochainClass_eq_cochainClass_iff`: two homogeneous cocycles of positive degree have the
  same class exactly when their difference is a coboundary, and `TopRep.cochainClass_eq_of_sub_eq_d`
  is the direction that compares two explicit representatives.
* `TauCeti.ContinuousCohomology.map_cochainClass`: the map of a compatible pair on the class of a
  homogeneous cocycle.
-/

public section

namespace TopRep

noncomputable section

open CategoryTheory

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The functor taking a representation to a fixed degree of its coinduced resolution. -/
@[expose, simps -isSimp obj map]
def resolutionFunctor (n : ℕ) :
    TopRep.{max v w} R G ⥤ TopRep.{max v w} R G where
  obj X := resolutionX X n
  map f := _root_.ContinuousCohomology.resolutionMap f n
  map_id _ := _root_.ContinuousCohomology.resolutionMap_id n
  map_comp f g := _root_.ContinuousCohomology.resolutionMap_comp f g n

attribute [simp] resolutionFunctor_obj
-- Let the generic functor laws simplify identities and composites first.
attribute [simp low] resolutionFunctor_map

end

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

/-- The action on a successor level of the coinduced resolution, at a point:
`(g • F) x = g • F (g⁻¹ * x)`. -/
@[simp]
theorem resolutionX_succ_ρ_apply_apply (n : ℕ) (g : G) (F : (resolutionX X (n + 1)).V) (x : G) :
    ((resolutionX X (n + 1)).ρ g F) x = (resolutionX X n).ρ g (F (g⁻¹ * x)) :=
  ContRepresentation.coind₁_apply_apply (resolutionX X n).ρ g F x

/-- The successor differential of the coinduced resolution, at a point:
`(d (n + 1) F) x = F - d n (F x)`. -/
@[simp]
theorem hom_d_succ_apply_apply (n : ℕ) (F : (resolutionX X (n + 1)).V) (x : G) :
    ((d X (n + 1)).hom F) x = F - (d X n).hom (F x) :=
  (rfl)

/-- **Summed evaluations contract the coinduced resolution up to a multiple.** For an element
`F : C(G, Xₘ)` of the degree `m + 1` term of the coinduced resolution and finitely many points
`σ i` of `G`, `dₘ (∑ᵢ F (σ i)) + ∑ᵢ (dₘ₊₁ F) (σ i) = |ι| • F`. Each summand is the identity
`dₘ (F x) + (dₘ₊₁ F) x = F` saying that evaluation at a point contracts the resolution. -/
theorem d_sum_apply_add_sum_d_apply {ι : Type*} [Fintype ι] (σ : ι → G) (m : ℕ)
    (F : (resolutionX X (m + 1)).V) :
    (d X m).hom (∑ i, (F : C(G, (resolutionX X m).V)) (σ i)) +
      ∑ i, ((d X (m + 1)).hom F : C(G, (resolutionX X (m + 1)).V)) (σ i) =
        Fintype.card ι • F := by
  rw [map_sum, ← Finset.sum_add_distrib]
  simp [hom_d_succ, sub_apply]

/-- An element `F : C(G, Xₘ)` of the degree `m + 1` term of the coinduced resolution that the
differential kills is the differential of its value at `1`. -/
theorem eq_hom_d_apply_one_of_hom_d_succ_eq_zero (m : ℕ) {F : (resolutionX X (m + 1)).V}
    (hF : (d X (m + 1)).hom F = 0) :
    F = (d X m).hom ((F : C(G, (resolutionX X m).V)) 1) := by
  have h := congrArg (fun F' : (resolutionX X (m + 2)).V ↦ F' 1) hF
  rw [hom_d_succ_apply_apply, zero_apply] at h
  exact sub_eq_zero.mp h

/-- **The coinduced resolution is exact**: in degree `m + 1`, the kernel of the differential is the
range of the preceding one. -/
theorem exact_hom_d (m : ℕ) : Function.Exact (d X m).hom (d X (m + 1)).hom := fun F ↦
  ⟨fun hF ↦ ⟨_, (eq_hom_d_apply_one_of_hom_d_succ_eq_zero X m hF).symm⟩, by
    rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom y) (d_comp_d X m)⟩

/-- If every coefficient is its own additive inverse, then so is every element of every term of
the coinduced resolution, the terms being iterated spaces of continuous functions into the
coefficients. -/
theorem resolutionX_add_self_eq_zero (hX : ∀ x : X.V, x + x = 0) :
    ∀ (n : ℕ) (F : (resolutionX X n).V), F + F = 0
  | 0, F => hX F
  | n + 1, F => ContinuousMap.ext fun g ↦ resolutionX_add_self_eq_zero hX n (F g)

variable {X}

/-- A homogeneous zero-cocycle is the constant resolution element at its value at `1`. -/
theorem homogeneousCochains.eq_d_zero_apply_of_d_eq_zero
    {a : (homogeneousCochains X).X 0}
    (ha : ((homogeneousCochains X).d 0 1).hom a = 0) :
    a.val = (d X 0).hom (a.val 1) :=
  eq_hom_d_apply_one_of_hom_d_succ_eq_zero X 0
    ((homogeneousCochains.d_apply X 0 a).symm.trans (congrArg Subtype.val ha))

/-- A homogeneous zero-cochain is determined by its value at `1`: `a g = g • a 1`, by invariance
under `g`. -/
theorem homogeneousCochains.zero_apply_eq_ρ_apply_one (a : (homogeneousCochains X).X 0) (g : G) :
    a.val g = X.ρ g (a.val 1) := by
  have h := congrArg (fun F : C(G, X.V) ↦ F g) (a.property g)
  simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] using h.symm

/-- A homogeneous one-cochain is determined by its values at `(1, g)`:
`a g₀ g₁ = g₀ • a 1 (g₀⁻¹ * g₁)`, by invariance under `g₀`. -/
theorem homogeneousCochains.apply_eq_ρ_apply_one (a : (homogeneousCochains X).X 1)
    (g₀ g₁ : G) : a.val g₀ g₁ = X.ρ g₀ (a.val 1 (g₀⁻¹ * g₁)) := by
  have h := congrArg (fun F : C(G, C(G, X.V)) ↦ F g₀ g₁) (a.property g₀)
  simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] using h.symm

/-- The homogeneous differential of a zero-cochain, evaluated: `(d a) g₀ g₁ = a g₁ - a g₀`. -/
-- Not a `simp` lemma, for the reason given at `TopRep.homogeneousCochains.d_one_apply`.
theorem homogeneousCochains.d_zero_apply (a : (homogeneousCochains X).X 0) (g₀ g₁ : G) :
    ((((homogeneousCochains X).d 0 1).hom a).val : C(G, C(G, X.V))) g₀ g₁ =
      a.val g₁ - a.val g₀ := by
  rw [homogeneousCochains.d_apply]
  simp only [hom_d_succ, d_zero, hom_ofHom, sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousLinearMap.coe_toContinuousMap,
    ContIntertwiningMap.toContinuousLinearMap_apply]

/-- The homogeneous differential of a one-cochain, evaluated:
`(d a) g₀ g₁ g₂ = a g₁ g₂ - (a g₀ g₂ - a g₀ g₁)`. -/
-- Not a `simp` lemma: `simp` rewrites the differential `(homogeneousCochains X).d 1 (1 + 1)` on
-- the left-hand side through `CategoryTheory.Functor.mapHomologicalComplex_obj_d` and
-- `CochainComplex.of_d`, so the statement is not in `simp`-normal form; use it with `rw` or
-- `simp only`.
theorem homogeneousCochains.d_one_apply (a : (homogeneousCochains X).X 1) (g₀ g₁ g₂ : G) :
    ((((homogeneousCochains X).d 1 (1 + 1)).hom a).val : C(G, C(G, C(G, X.V)))) g₀ g₁ g₂ =
      a.val g₁ g₂ - (a.val g₀ g₂ - a.val g₀ g₁) := by
  rw [homogeneousCochains.d_apply]
  simp only [hom_d_succ, d_zero, hom_ofHom, sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun, sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply]
  rfl

/-- A homogeneous one-cocycle satisfies `a g₀ g₂ = a g₀ g₁ + a g₁ g₂`. -/
theorem homogeneousCochains.apply_eq_add_of_d_eq_zero {a : (homogeneousCochains X).X 1}
    (ha : ((homogeneousCochains X).d 1 (1 + 1)).hom a = 0) (g₀ g₁ g₂ : G) :
    a.val g₀ g₂ = a.val g₀ g₁ + a.val g₁ g₂ := by
  have h := congrArg (fun z : (homogeneousCochains X).X (1 + 1) ↦
    (z.val : C(G, C(G, C(G, X.V)))) g₀ g₁ g₂) ha
  rw [homogeneousCochains.d_one_apply] at h
  -- the right-hand side is the zero cochain, evaluated
  change _ = (0 : X.V) at h
  rw [sub_sub_eq_add_sub, sub_eq_zero] at h
  rw [← h, add_comm]

/-- The homogeneous differential of a two-cochain, evaluated:
`(d a) g₀ g₁ g₂ g₃ = a g₁ g₂ g₃ - (a g₀ g₂ g₃ - (a g₀ g₁ g₃ - a g₀ g₁ g₂))`. -/
-- Not a `simp` lemma, for the reason given at `TopRep.homogeneousCochains.d_one_apply`.
theorem homogeneousCochains.d_two_apply (a : (homogeneousCochains X).X 2) (g₀ g₁ g₂ g₃ : G) :
    ((((homogeneousCochains X).d 2 (2 + 1)).hom a).val : C(G, C(G, C(G, C(G, X.V)))))
        g₀ g₁ g₂ g₃ =
      a.val g₁ g₂ g₃ - (a.val g₀ g₂ g₃ - (a.val g₀ g₁ g₃ - a.val g₀ g₁ g₂)) := by
  rw [homogeneousCochains.d_apply]
  simp only [hom_d_succ, d_zero, hom_ofHom, sub_apply,
    ContRepresentation.coind₁ι_toFun, ContRepresentation.coind₁Map_toFun, sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply]
  rfl

/-! ### Classes of homogeneous cocycles -/

variable (X) (n : ℕ)

/-- The class in continuous cohomology of a homogeneous `n`-cochain `a` whose differential
vanishes: the class of the cocycle that `a` determines. -/
noncomputable def cochainClass (a : (homogeneousCochains X).X n)
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0) : continuousCohomology n X :=
  ContinuousCohomology.π X n
    ((homogeneousCochains X).cyclesMkOfEq a (n + 1) (CochainComplex.next ℕ n) ha)

/-- `cochainClass` is the class map `ContinuousCohomology.π` applied to the cocycle determined by
the cochain. -/
theorem cochainClass_def (a : (homogeneousCochains X).X n)
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0) :
    X.cochainClass n a ha =
      ContinuousCohomology.π X n
        ((homogeneousCochains X).cyclesMkOfEq a (n + 1) (CochainComplex.next ℕ n) ha) :=
  (rfl)

variable {X n}

/-- The class of the underlying cochain of a cocycle is the class of the cocycle. -/
-- Not a `simp` lemma: `simp` rewrites the type of the cochain on the left-hand side through
-- `CategoryTheory.Functor.mapHomologicalComplex_obj_X`, so the statement is not in `simp`-normal
-- form.
theorem cochainClass_iCycles (z : ContinuousCohomology.cocycles X n) :
    X.cochainClass n ((homogeneousCochains X).iCycles n z)
        ((homogeneousCochains X).d_iCycles_apply (n + 1) z) =
      ContinuousCohomology.π X n z := by
  rw [cochainClass_def]
  congr 1
  apply (homogeneousCochains X).iCycles_injective n
  rw [HomologicalComplex.iCycles_cyclesMkOfEq]

/-- **The class map is additive**: the class of a sum of homogeneous cocycles is the sum of their
classes. -/
@[simp]
theorem cochainClass_add (a b : (homogeneousCochains X).X n)
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0)
    (hb : ((homogeneousCochains X).d n (n + 1)).hom b = 0) :
    X.cochainClass n (a + b) (by rw [map_add, ha, hb, add_zero]) =
      X.cochainClass n a ha + X.cochainClass n b hb := by
  rw [cochainClass_def, cochainClass_def, cochainClass_def, ← map_add]
  congr 1
  apply (homogeneousCochains X).iCycles_injective n
  rw [map_add, HomologicalComplex.iCycles_cyclesMkOfEq, HomologicalComplex.iCycles_cyclesMkOfEq,
    HomologicalComplex.iCycles_cyclesMkOfEq]

/-- The class of the zero cochain is zero. -/
@[simp]
theorem cochainClass_zero : X.cochainClass n 0 (map_zero _) = 0 := by
  rw [cochainClass_def, ← map_zero (ContinuousCohomology.π X n).hom]
  congr 1
  apply (homogeneousCochains X).iCycles_injective n
  rw [map_zero, HomologicalComplex.iCycles_cyclesMkOfEq]

/-- **The class map is linear**: the class of a scalar multiple of a homogeneous cocycle is the
scalar multiple of its class. -/
@[simp]
theorem cochainClass_smul (r : k) (a : (homogeneousCochains X).X n)
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0) :
    X.cochainClass n (r • a) (by rw [map_smul, ha, smul_zero]) = r • X.cochainClass n a ha := by
  rw [cochainClass_def, cochainClass_def, ← map_smul]
  congr 1
  apply (homogeneousCochains X).iCycles_injective n
  rw [map_smul, HomologicalComplex.iCycles_cyclesMkOfEq, HomologicalComplex.iCycles_cyclesMkOfEq]

/-- Any reading `ev` of homogeneous cochains, applied to a cocycle transported along an equality
`X = Y` of coefficient objects, is the `cast` of its reading of the untransported cocycle. Once the
reading lands in a type that does not depend on the coefficient object up to definitional
equality, the `cast` is the identity (`cast_eq`). -/
theorem eval_iCycles_eqToHom {Y : TopRep k G} (h : X = Y) (z : ContinuousCohomology.cocycles X n)
    {T : TopRep k G → Sort*} (ev : ∀ B : TopRep k G, (homogeneousCochains B).X n → T B) :
    ev Y ((homogeneousCochains Y).iCycles n
        (CategoryTheory.eqToHom (congrArg (ContinuousCohomology.cocycles · n) h) z)) =
      cast (congrArg T h) (ev X ((homogeneousCochains X).iCycles n z)) := by
  subst h
  simp only [CategoryTheory.eqToHom_refl, CategoryTheory.ConcreteCategory.id_apply, cast_eq]

/-- Transporting the class of a cocycle `z` along an equality `X = Y` of coefficient objects gives
the class of any homogeneous cochain of `Y` that the transported cocycle presents. -/
theorem eqToHom_π_eq_cochainClass {Y : TopRep k G} (h : X = Y)
    (z : ContinuousCohomology.cocycles X n) (a : (homogeneousCochains Y).X n)
    (ha : ((homogeneousCochains Y).d n (n + 1)).hom a = 0)
    (hza : (homogeneousCochains Y).iCycles n
      (CategoryTheory.eqToHom (congrArg (ContinuousCohomology.cocycles · n) h) z) = a) :
    (CategoryTheory.eqToHom (congrArg (continuousCohomology n) h)).hom
        (ContinuousCohomology.π X n z) =
      Y.cochainClass n a ha := by
  subst h hza
  simpa using (cochainClass_iCycles z).symm

/-- Every continuous cohomology class is the class of a homogeneous cocycle. -/
theorem exists_cochainClass_eq (x : continuousCohomology n X) :
    ∃ (a : (homogeneousCochains X).X n) (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0),
      X.cochainClass n a ha = x := by
  obtain ⟨z, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n x
  exact ⟨_, _, cochainClass_iCycles z⟩

/-- **Cohomologous cocycles, and only they, have the same class.** In degree `n = j + 1`, two
homogeneous cocycles have the same class exactly when their difference is the differential of a
homogeneous `j`-cochain. -/
theorem cochainClass_eq_cochainClass_iff {j : ℕ} (hj : j + 1 = n)
    {a b : (homogeneousCochains X).X n}
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0)
    (hb : ((homogeneousCochains X).d n (n + 1)).hom b = 0) :
    X.cochainClass n a ha = X.cochainClass n b hb ↔
      ∃ c : (homogeneousCochains X).X j, a - b = ((homogeneousCochains X).d j n).hom c := by
  subst hj
  rw [cochainClass_def, cochainClass_def, ← sub_eq_zero, ← map_sub,
    (homogeneousCochains X).homologyπ_eq_zero_iff (j + 1) (CochainComplex.prev_nat_succ j)]
  refine exists_congr fun c => ?_
  rw [← (homogeneousCochains X).iCycles_injective (j + 1) |>.eq_iff, map_sub,
    HomologicalComplex.iCycles_cyclesMkOfEq, HomologicalComplex.iCycles_cyclesMkOfEq,
    HomologicalComplex.iCycles_toCycles_apply, eq_comm]

/-- Homogeneous cocycles whose difference is a coboundary have the same class. -/
theorem cochainClass_eq_of_sub_eq_d {j : ℕ} (hj : j + 1 = n)
    {a b : (homogeneousCochains X).X n}
    (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0)
    (hb : ((homogeneousCochains X).d n (n + 1)).hom b = 0)
    (c : (homogeneousCochains X).X j) (hc : a - b = ((homogeneousCochains X).d j n).hom c) :
    X.cochainClass n a ha = X.cochainClass n b hb :=
  (cochainClass_eq_cochainClass_iff hj ha hb).2 ⟨c, hc⟩

end TopRep

namespace TauCeti.ContinuousCohomology

open CategoryTheory TopRep

universe u v w

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H}

/-- The map of a compatible pair carries the class of a homogeneous cocycle `a` to the class of
its image under Mathlib's cochain map `ContinuousCohomology.cochainsResMap φ f`. -/
@[simp]
theorem map_cochainClass (f : TopRep.res (φ : H →* G) X ⟶ Y) {n : ℕ}
    (a : (homogeneousCochains X).X n) (ha : ((homogeneousCochains X).d n (n + 1)).hom a = 0) :
    _root_.ContinuousCohomology.resMap φ f n (X.cochainClass n a ha) =
      Y.cochainClass n (((_root_.ContinuousCohomology.cochainsResMap φ f).f n).hom a) (by
        rw [← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
          ConcreteCategory.comp_apply, ha, map_zero]) := by
  rw [cochainClass_def, cochainClass_def]
  exact HomologicalComplex.homologyMap_homologyπ_cyclesMkOfEq _ _ _ _ _

end TauCeti.ContinuousCohomology
