/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.RingTheory.KrullSchmidt.Multiplicity
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.ModuleCat.Indecomposable

/-!
# Indecomposable classes in the split Grothendieck group of finitely generated modules

Let `R` be a left Artinian ring. Every finitely generated `R`-module has finite length, so the
Krull-Schmidt theorem applies to it: it is a finite direct sum of indecomposable modules, and the
summands are unique up to a matching. The split Grothendieck group `TauCeti.SplitK0` of the
category `FGModuleCat R` of finitely generated modules is therefore free abelian on the
isomorphism classes of indecomposable finitely generated modules.

The coordinates are the Krull-Schmidt multiplicities `TauCeti.indecomposableMultiplicity`: the
number of summands isomorphic to a fixed module `N` is additive on direct sums, hence on the
biproduct relations of split `K₀`. On a pairwise nonisomorphic family of indecomposables these
coordinates form the Kronecker delta, which gives linear independence. If the family meets every
indecomposable module up to isomorphism, the decomposition of each module into indecomposables
writes its class as a sum of members of the family, which gives spanning.

Split `K₀` imposes only the relations of split short exact sequences. It is therefore in general
larger than the Grothendieck group `G₀(mod R)` of the canonical exact structure, which identifies
the class of a module with the sum of the classes of its composition factors.

## Main definitions

* `TauCeti.SplitK0.indecomposableCoordinate`: the homomorphism from split `K₀` of `FGModuleCat R`
  reading the Krull-Schmidt multiplicity of a fixed module.
* `TauCeti.SplitK0.indecomposableClassBasis`: the `ℤ`-basis of split `K₀` of `FGModuleCat R`
  given by a pairwise nonisomorphic family of indecomposable modules meeting every indecomposable
  module.

## Main results

* `TauCeti.SplitK0.indecomposableCoordinate_of`: the coordinate of a class is the Krull-Schmidt
  multiplicity.
* `TauCeti.SplitK0.linearIndependent_of`: pairwise nonisomorphic indecomposable modules have
  linearly independent classes.
* `TauCeti.SplitK0.span_range_of_eq_top`: a family meeting every indecomposable module spans.
* `TauCeti.SplitK0.indecomposableClassBasis_repr_apply`: the coordinates in the basis are the
  Krull-Schmidt multiplicities.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 5.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory
  of Associative Algebras I*, Chapter I, Section 4, for the Krull-Schmidt theorem.
* The construction follows the indecomposable-projective basis
  `TauCeti.indecomposableProjectiveClassBasis` of `K₀(proj R)`, in
  `TauCeti/RepresentationTheory/GrothendieckGroup/ProjectiveBasis.lean`.
-/

public section

namespace TauCeti

namespace SplitK0

open CategoryTheory CategoryTheory.Limits

universe u v w

variable (R : Type u) [Ring R] [IsArtinianRing R]

/-! ### The multiplicity coordinates -/

section Coordinate

variable (N : Type w) [AddCommGroup N] [Module R N]

/-- The Krull-Schmidt multiplicity of `N`, as an additive invariant of finitely generated
modules: a biproduct is a product of modules, and multiplicities add over products. -/
private noncomputable def indecomposableInvariant :
    AdditiveInvariant (FGModuleCat.{v} R) ℤ where
  obj X := (indecomposableMultiplicity R X N : ℤ)
  map_iso _ _ e :=
    congrArg Int.ofNat
      (indecomposableMultiplicity_eq_of_linearEquiv (FGModuleCat.isoToLinearEquiv e))
  map_biprod X Y := by
    rw [indecomposableMultiplicity_eq_of_linearEquiv
      (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y))]
    exact congrArg Int.ofNat indecomposableMultiplicity_prod

/-- **The Krull-Schmidt coordinate** of a fixed module `N` on split `K₀` of finitely generated
modules. On the class of a module `M` it is the number of summands of `M` isomorphic to `N` in a
decomposition of `M` into indecomposables. It is useful as a coordinate when `N` is
indecomposable, and identically zero otherwise
(`TauCeti.indecomposableMultiplicity_eq_zero_of_not_isIndecomposableModule`). -/
noncomputable def indecomposableCoordinate : SplitK0.{u} (FGModuleCat.{v} R) →+ ℤ :=
  lift (indecomposableInvariant R N)

/-- The coordinate of an object class is its Krull-Schmidt multiplicity. -/
@[simp]
theorem indecomposableCoordinate_of (X : FGModuleCat.{v} R) :
    indecomposableCoordinate R N (of X) = indecomposableMultiplicity R X N :=
  lift_of _ _

end Coordinate

variable {R}

/-- An indecomposable finitely generated module has coordinate one on its own class. -/
theorem indecomposableCoordinate_self {X : FGModuleCat.{v} R} (hX : Indecomposable X) :
    indecomposableCoordinate R X (of X) = 1 := by
  rw [indecomposableCoordinate_of]
  exact_mod_cast indecomposableMultiplicity_self
    ((indecomposable_iff_isIndecomposableModule X.obj).mp
      ((FGModuleCat.indecomposable_obj_iff X).mpr hX))
    (LinearEquiv.refl R _)

/-- The coordinate of an indecomposable finitely generated module `Y` on the class of a
nonisomorphic module `X` vanishes. -/
theorem indecomposableCoordinate_eq_zero {X Y : FGModuleCat.{v} R} (hY : Indecomposable Y)
    (h : IsEmpty (Y ≅ X)) : indecomposableCoordinate R X (of Y) = 0 := by
  rw [indecomposableCoordinate_of]
  exact_mod_cast indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv
    ((indecomposable_iff_isIndecomposableModule Y.obj).mp
      ((FGModuleCat.indecomposable_obj_iff Y).mpr hY))
    ⟨fun e ↦ h.false e.toFGModuleCatIso⟩

/-! ### Linear independence and spanning -/

section Family

variable {I : Type*} (P : I → FGModuleCat.{v} R)

/-- **Pairwise nonisomorphic indecomposable finitely generated modules have linearly independent
classes in split `K₀`.** -/
theorem linearIndependent_of (hind : ∀ i, Indecomposable (P i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (P i ≅ P j)) :
    LinearIndependent ℤ fun i ↦ (of (P i) : SplitK0.{u} (FGModuleCat.{v} R)) :=
  LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i ↦ (indecomposableCoordinate R (P i)).toIntLinearMap)
    (fun _ j hij ↦ indecomposableCoordinate_eq_zero (hind j) (hnoniso hij.symm))
    (fun i ↦ indecomposableCoordinate_self (hind i))

/-- **A family meeting every indecomposable finitely generated module spans split `K₀`.** Every
finitely generated module over an Artinian ring is a finite biproduct of indecomposable modules,
and split `K₀` sends a finite biproduct to the sum of the classes of its summands. -/
theorem span_range_of_eq_top
    (hexh : ∀ M : FGModuleCat.{v} R, Indecomposable M → ∃ i, Nonempty (M ≅ P i)) :
    Submodule.span ℤ (Set.range fun i ↦ (of (P i) : SplitK0.{u} (FGModuleCat.{v} R))) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  clear ‹x ∈ ⊤›
  induction x using induction_on with
  | zero => exact Submodule.zero_mem _
  | of X =>
    obtain ⟨n, F, hF, ⟨e⟩⟩ := FGModuleCat.exists_indecomposable_iso_biproduct X
    rw [of_congr e, of_biproduct]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨i, ⟨e'⟩⟩ := hexh (F j) ((FGModuleCat.indecomposable_obj_iff (F j)).mp (hF j))
    rw [of_congr e']
    exact Submodule.subset_span (Set.mem_range_self i)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | neg x hx => exact Submodule.neg_mem _ hx

/-- **The indecomposable basis of split `K₀` of finitely generated modules** over an Artinian
ring. Its basis vector at `i` is the class `[P i]`. The hypotheses say that the chosen modules are
indecomposable, pairwise nonisomorphic, and meet every indecomposable finitely generated module up
to isomorphism. -/
noncomputable def indecomposableClassBasis (hind : ∀ i, Indecomposable (P i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (P i ≅ P j))
    (hexh : ∀ M : FGModuleCat.{v} R, Indecomposable M → ∃ i, Nonempty (M ≅ P i)) :
    Module.Basis I ℤ (SplitK0.{u} (FGModuleCat.{v} R)) :=
  Module.Basis.mk (linearIndependent_of P hind hnoniso)
    (span_range_of_eq_top P hexh).ge

variable (hind : ∀ i, Indecomposable (P i)) (hnoniso : Pairwise fun i j ↦ IsEmpty (P i ≅ P j))
  (hexh : ∀ M : FGModuleCat.{v} R, Indecomposable M → ∃ i, Nonempty (M ≅ P i))

/-- The basis vector of `TauCeti.SplitK0.indecomposableClassBasis` at `i` is the class
`[P i]`. -/
@[simp]
theorem indecomposableClassBasis_apply (i : I) :
    indecomposableClassBasis P hind hnoniso hexh i = of (P i) :=
  Module.Basis.mk_apply _ _ i

/-- **The coordinates in the indecomposable basis are the Krull-Schmidt multiplicities**: the
coordinate of `x` at `i` is the multiplicity of `P i`. -/
@[simp]
theorem indecomposableClassBasis_repr_apply (x : SplitK0.{u} (FGModuleCat.{v} R)) (i : I) :
    (indecomposableClassBasis P hind hnoniso hexh).repr x i =
      indecomposableCoordinate R (P i) x := by
  classical
  -- Both sides are additive in `x` and agree on the basis vectors, by the Kronecker delta.
  have h : (indecomposableClassBasis P hind hnoniso hexh).coord i =
      (indecomposableCoordinate R (P i)).toIntLinearMap := by
    refine (indecomposableClassBasis P hind hnoniso hexh).ext fun j ↦ ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, indecomposableClassBasis_apply,
      AddMonoidHom.coe_toIntLinearMap, Finsupp.single_apply]
    split_ifs with hji
    · subst hji
      exact (indecomposableCoordinate_self (hind j)).symm
    · exact (indecomposableCoordinate_eq_zero (hind j) (hnoniso hji)).symm
  exact LinearMap.congr_fun h x

end Family

end SplitK0

end TauCeti
