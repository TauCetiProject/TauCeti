/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The norm on unit groups

The norm `Algebra.norm R : S →* R` of an `R`-algebra is multiplicative, so it sends units to
units. `TauCeti.Algebra.normUnits` packages that as a homomorphism `Sˣ →* Rˣ`. This is the form a
statement about the norm of an invertible element wants: the value is a unit by construction, so
no choice of proof that it is nonzero has to be carried alongside it.

No finiteness hypothesis is needed here, because `Algebra.norm` itself has none: it is the
determinant of multiplication, which is `1` when `S` is not module-finite over `R`
(`Algebra.norm_eq_one_of_not_module_finite`). A consumer that cares about the value — for instance
the non-split torus of `GL₂` in
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/NonSplitTorus/Basic.lean` — supplies its own
finiteness where the value is computed.

## Main definitions

* `TauCeti.Algebra.normUnits`: the algebra norm read as a homomorphism `Sˣ →* Rˣ`.
* `TauCeti.normGroup`: the image of the norm on units in a finite field extension.

## Main results

* `TauCeti.Algebra.pow_finrank_mem_range_normUnits`: in a free algebra, the `finrank`-th power of
  a unit of the base is a norm; `TauCeti.Algebra.range_powMonoidHom_le_range_normUnits` does the
  same for every `n`-th power with `n` a multiple of the rank.
* `TauCeti.Algebra.normUnits_comp_normUnits`: the norm on units is transitive in a tower.
* `TauCeti.Algebra.range_powMonoidHom_le_range_normUnits_baseChange`: powers by the rank of a
  free algebra are norms after any commutative base change.
* `AlgEquiv.range_normUnits_eq`: isomorphic algebras have the same norms.
* `AlgHom.normGroup_le_normGroup`: a larger extension has a smaller norm group.
* `TauCeti.pow_finrank_mem_normGroup`: the `[L : K]`-th power of an element of `Kˣ` is a norm.
-/

public section

namespace TauCeti

variable (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]

/-- **The norm as a homomorphism of unit groups.** The norm of a unit is a unit, because the norm
is multiplicative; this is `Algebra.norm R` read as a map `Sˣ →* Rˣ`. -/
noncomputable def Algebra.normUnits : Sˣ →* Rˣ :=
  Units.map (Algebra.norm R : S →* R)

/-- The value underlying `TauCeti.Algebra.normUnits` is the ordinary norm. -/
@[simp]
theorem Algebra.coe_normUnits (x : Sˣ) : (Algebra.normUnits R x : R) = Algebra.norm R (x : S) := by
  simp [Algebra.normUnits]

/-- **The norm of a scalar.** In a free `R`-algebra `S`, the norm of a unit `a` of `R`, viewed in
`S`, is `a ^ finrank R S`. -/
@[simp]
theorem Algebra.normUnits_unitsMap_algebraMap [Module.Free R S] (a : Rˣ) :
    Algebra.normUnits R (Units.map (algebraMap R S : R →* S) a) = a ^ Module.finrank R S :=
  Units.ext <| by simp

/-- **Powers by the rank are norms.** In a free `R`-algebra `S` the norm of `a ∈ R` is
`a ^ finrank R S`, so that power of a unit of `R` is the norm of a unit of `S`. -/
theorem Algebra.pow_finrank_mem_range_normUnits [Module.Free R S] (a : Rˣ) :
    a ^ Module.finrank R S ∈ (Algebra.normUnits R : Sˣ →* Rˣ).range :=
  ⟨Units.map (algebraMap R S : R →* S) a, Algebra.normUnits_unitsMap_algebraMap R a⟩

/-- **Powers by a multiple of the rank are norms.** In a free `R`-algebra `S` whose rank divides
`n`, every `n`-th power of a unit of `R` is the norm of a unit of `S`. -/
theorem Algebra.range_powMonoidHom_le_range_normUnits [Module.Free R S] {n : ℕ}
    (hn : Module.finrank R S ∣ n) :
    (powMonoidHom n : Rˣ →* Rˣ).range ≤ (Algebra.normUnits R : Sˣ →* Rˣ).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, rfl⟩ := hn
  rw [powMonoidHom_apply, pow_mul']
  exact Algebra.pow_finrank_mem_range_normUnits R (a ^ k)

/-- **Transitivity of the norm on units.** In a tower `B/A/R` of free algebras, the norm from `B`
to `R` is the norm from `A` to `R` after the norm from `B` to `A`. -/
theorem Algebra.normUnits_comp_normUnits {A B : Type*} [CommRing A] [Ring B] [Algebra R A]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Free R A] [Module.Free A B] :
    (Algebra.normUnits R : Aˣ →* Rˣ).comp (Algebra.normUnits A : Bˣ →* Aˣ) =
      Algebra.normUnits R :=
  MonoidHom.ext fun y ↦ Units.ext (by simp [Algebra.norm_norm])

variable {R} in
/-- **Isomorphic algebras have the same norms**: a `R`-algebra isomorphism `S ≃ₐ[R] S'` identifies
the ranges of the norms on units, `N_{S/R}(Sˣ) = N_{S'/R}(S'ˣ)`. -/
theorem _root_.AlgEquiv.range_normUnits_eq {S' : Type*} [Ring S'] [Algebra R S'] (e : S ≃ₐ[R] S') :
    (Algebra.normUnits R : Sˣ →* Rˣ).range = (Algebra.normUnits R : S'ˣ →* Rˣ).range := by
  ext a
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨Units.map e.toMonoidHom y, ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨Units.map e.symm.toMonoidHom y, ?_⟩⟩ <;>
  · rw [← hy]
    ext
    simp [Algebra.norm_eq_of_algEquiv]

section BaseChange

open scoped TensorProduct

variable (S) [Module.Free R S]

/-- **Powers by the rank are norms after base change.** For a free `R`-algebra `S` and any
commutative `R`-algebra `F`, a `Module.finrank R S`-th power in `Fˣ` is the norm of a unit of
`F ⊗[R] S`. When `F` is nontrivial, base change preserves the rank. If `S` is not module-finite
over `R`, the exponent is `0` and the statement is trivial. -/
theorem Algebra.range_powMonoidHom_le_range_normUnits_baseChange
    (F : Type*) [CommRing F] [Algebra R F] :
    (powMonoidHom (Module.finrank R S) : Fˣ →* Fˣ).range ≤
      (Algebra.normUnits F (S := F ⊗[R] S)).range := by
  nontriviality F
  have : Nontrivial R := (algebraMap R F).domain_nontrivial
  exact Algebra.range_powMonoidHom_le_range_normUnits F (by rw [Module.finrank_baseChange])

end BaseChange

section NormGroup

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The norm group `N_{L/K}(Lˣ)` of a finite field extension `L/K`: the image in `Kˣ` of the field
norm on units, `Algebra.normUnits K : Lˣ →* Kˣ`. Finiteness is required because `Algebra.norm K`
is identically `1` on an infinite extension. -/
noncomputable def normGroup [_hfin : Module.Finite K L] : Subgroup Kˣ :=
  (Algebra.normUnits K : Lˣ →* Kˣ).range

/-- The norm group is the range of the norm on units. -/
theorem normGroup_def [Module.Finite K L] :
    normGroup K L = (Algebra.normUnits K : Lˣ →* Kˣ).range :=
  (rfl)

variable {K L} in
/-- An element of `Kˣ` lies in the norm group exactly when it is the norm of a unit of `L`. -/
@[simp]
theorem mem_normGroup_iff [Module.Finite K L] {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.norm K (y : L) = x := by
  simp [normGroup, Units.ext_iff]

variable {K L} in
/-- An element of `Kˣ` lies in the norm group exactly when it is `Algebra.normUnits K y` for a
unit `y` of `L`. -/
theorem mem_normGroup_iff_exists_normUnits [Module.Finite K L] {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.normUnits K y = x :=
  Iff.rfl

/-- The norm of a unit of `L` lies in the norm group `N_{L/K}(Lˣ)`. -/
theorem normUnits_mem_normGroup [Module.Finite K L] (y : Lˣ) :
    Algebra.normUnits K y ∈ normGroup K L :=
  ⟨y, rfl⟩

variable {K L} in
/-- **A larger extension has a smaller norm group.** A `K`-algebra map `f : M →ₐ[K] L` of finite
extensions makes `L` an extension of `M`, and by transitivity of the norm every norm from `L` is
a norm from `M`. -/
theorem _root_.AlgHom.normGroup_le_normGroup {M : Type*} [Field M] [Algebra K M] [Module.Finite K L]
    [Module.Finite K M] (f : M →ₐ[K] L) : normGroup K L ≤ normGroup K M := by
  let _ : Algebra M L := f.toRingHom.toAlgebra
  have : IsScalarTower K M L := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Module.Finite M L := .of_restrictScalars_finite K M L
  rintro _ ⟨y, rfl⟩
  exact ⟨Algebra.normUnits M y, Units.ext (by simp [Algebra.norm_norm])⟩

variable {K} in
/-- **Powers to the degree are norms.** The norm of `a ∈ K` from `L` is `a ^ [L : K]`, so
`a ^ [L : K]` lies in the norm group `N_{L/K}(Lˣ)`. -/
theorem pow_finrank_mem_normGroup [Module.Finite K L] (a : Kˣ) :
    a ^ Module.finrank K L ∈ normGroup K L :=
  Algebra.pow_finrank_mem_range_normUnits K a

end NormGroup

end TauCeti
