/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.RepresentationTheory.Basic

/-!
# Scalar multiples of a representation

Let `ρ` be a representation of a group `G` on a `k`-module `V`. The units of `k` act on `V` by
scalars, and these commute with every linear map, so `(a, g) ↦ a • ρ(g)` is a group homomorphism
`kˣ × G →* GL(V)` (`Representation.scalarHom`). Its range consists of the linear automorphisms
that are scalar multiples of some `ρ(g)`.

Suppose that only `1 : G` acts by a unit scalar. Then an element `a • ρ(g)` of the range
determines `g` (`Representation.ker_scalarHom_le_ker_snd`), so the range maps onto `G`
(`Representation.scalarHomRangeSnd`) with kernel the scalars
(`Representation.scalarHomRangeSnd_eq_one_iff`). In particular, a subgroup of scalars of finite
index relative to that range forces `G` to be finite
(`Representation.finite_of_isFiniteRelIndex_of_forall_eq_scalarHom`). If moreover `k` acts
faithfully on `V`, the homomorphism is injective (`Representation.scalarHom_injective`).
-/

public noncomputable section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- The **scalar multiples of a representation**: the group homomorphism `(a, g) ↦ a • ρ(g)`
from `kˣ × G` to the linear automorphisms of `V`. Scalars commute with every linear map, so this
is a homomorphism. -/
def scalarHom : kˣ × G →* LinearMap.GeneralLinearGroup k V :=
  MonoidHom.noncommCoprod (Units.map (algebraMap k (Module.End k V)).toMonoidHom) ρ.asGroupHom
    fun a _ ↦ Units.ext (Algebra.commutes (a : k) _)

/-- The linear automorphism attached to `(a, g)` is `a • ρ(g)`. -/
@[simp]
theorem coe_scalarHom_apply (x : kˣ × G) :
    (ρ.scalarHom x : Module.End k V) = (x.1 : k) • ρ x.2 := by
  simp [scalarHom, MonoidHom.noncommCoprod_apply, Algebra.smul_def, asGroupHom_apply]

/-- A linear automorphism of `V` lies in the range of `Representation.scalarHom` exactly when it
is a scalar multiple of `ρ(g)` for some `g`. -/
theorem mem_range_scalarHom_iff (f : LinearMap.GeneralLinearGroup k V) :
    f ∈ ρ.scalarHom.range ↔ ∃ g : G, ∃ a : kˣ, (f : Module.End k V) = (a : k) • ρ g := by
  constructor
  · rintro ⟨⟨a, g⟩, rfl⟩
    exact ⟨g, a, ρ.coe_scalarHom_apply (a, g)⟩
  · rintro ⟨g, a, h⟩
    exact ⟨(a, g), Units.ext ((ρ.coe_scalarHom_apply (a, g)).trans h.symm)⟩

variable {ρ}

/-- **Only scalars act trivially.** If only `1 : G` acts by a unit scalar, then `a • ρ(g) = 1`
forces `g = 1`. -/
theorem ker_scalarHom_le_ker_snd
    (hρ : ∀ (g : G) (a : kˣ), (∀ v, ρ g v = (a : k) • v) → g = 1) :
    ρ.scalarHom.ker ≤ (MonoidHom.snd kˣ G).ker := by
  rintro ⟨a, g⟩ h
  have h' (v : V) : (a : k) • ρ g v = v := by
    simpa using LinearMap.congr_fun ((ρ.coe_scalarHom_apply (a, g)).symm.trans
      (congrArg Units.val (MonoidHom.mem_ker.mp h))) v
  exact hρ g a⁻¹ fun v ↦ by rw [← Units.smul_def, eq_inv_smul_iff, Units.smul_def, h' v]

/-- **Only the trivial pair acts trivially.** If `k` acts faithfully on `V` and only `1 : G`
acts by a unit scalar, then `a • ρ(g) = 1` forces `a = 1` and `g = 1`. -/
theorem scalarHom_injective [FaithfulSMul k V]
    (hρ : ∀ (g : G) (a : kˣ), (∀ v, ρ g v = (a : k) • v) → g = 1) :
    Function.Injective ρ.scalarHom := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨a, g⟩ h ↦ ?_
  obtain rfl : g = 1 := ker_scalarHom_le_ker_snd hρ h
  have ha : (a : k) = 1 := eq_of_smul_eq_smul (α := V) fun v ↦ by
    simpa using LinearMap.congr_fun ((ρ.coe_scalarHom_apply (a, 1)).symm.trans
      (congrArg Units.val h)) v
  exact Prod.ext (Units.ext ha) rfl

variable (hρ : ∀ (g : G) (a : kˣ), (∀ v, ρ g v = (a : k) • v) → g = 1)

/-- **The group element underlying a scalar multiple of `ρ(g)`.** If only `1 : G` acts by a unit
scalar, then a linear automorphism of the form `a • ρ(g)` determines `g`, and this is a
homomorphism onto `G` whose kernel consists of the scalars. -/
def scalarHomRangeSnd : ρ.scalarHom.range →* G :=
  ρ.scalarHom.rangeRestrict.liftOfSurjective ρ.scalarHom.rangeRestrict_surjective
    ⟨MonoidHom.snd _ _, (MonoidHom.ker_rangeRestrict _).trans_le (ker_scalarHom_le_ker_snd hρ)⟩

/-- The group element underlying `a • ρ(g)` is `g`. -/
@[simp]
theorem scalarHomRangeSnd_apply_scalarHom (x : kˣ × G) :
    scalarHomRangeSnd hρ ⟨ρ.scalarHom x, x, rfl⟩ = x.2 :=
  ρ.scalarHom.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ x

/-- Every element of the range is `a • ρ(g)` for its underlying group element `g` and some
scalar `a`. -/
theorem exists_scalarHom_scalarHomRangeSnd_eq (f : ρ.scalarHom.range) :
    ∃ a : kˣ, ρ.scalarHom (a, scalarHomRangeSnd hρ f) = f := by
  obtain ⟨_, x, rfl⟩ := f
  exact ⟨x.1, by rw [scalarHomRangeSnd_apply_scalarHom]⟩

/-- Every group element underlies an element of the range. -/
theorem scalarHomRangeSnd_surjective : Function.Surjective (scalarHomRangeSnd hρ) := fun g ↦
  ⟨⟨_, (1, g), rfl⟩, scalarHomRangeSnd_apply_scalarHom hρ _⟩

/-- **The kernel consists of the scalars**: an element of the range has trivial underlying group
element exactly when it is multiplication by a unit of `k`. -/
theorem scalarHomRangeSnd_eq_one_iff (f : ρ.scalarHom.range) :
    scalarHomRangeSnd hρ f = 1 ↔ ∃ a : kˣ, ρ.scalarHom (a, 1) = f := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_scalarHom_scalarHomRangeSnd_eq hρ f
    exact ⟨a, by rwa [h] at ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf⟩ := f
    subst ha
    exact scalarHomRangeSnd_apply_scalarHom hρ (a, 1)

include hρ in
/-- **Finiteness from a subgroup of scalars of finite relative index.** If only `1 : G` acts by a
unit scalar and `H` is a subgroup of the linear automorphisms of `V` consisting of scalars and of
finite index relative to the range of `Representation.scalarHom`, then `G` is finite. -/
theorem finite_of_isFiniteRelIndex_of_forall_eq_scalarHom
    (H : Subgroup (LinearMap.GeneralLinearGroup k V)) [H.IsFiniteRelIndex ρ.scalarHom.range]
    (hH : ∀ f ∈ H, ∃ a : kˣ, ρ.scalarHom (a, 1) = f) : Finite G := by
  -- the points of `H` in the range lie in the kernel, which therefore has finite index
  have hker : H.subgroupOf ρ.scalarHom.range ≤ (scalarHomRangeSnd hρ).ker := fun f hf ↦
    (scalarHomRangeSnd_eq_one_iff hρ f).2 (hH f (Subgroup.mem_subgroupOf.mp hf))
  have : (scalarHomRangeSnd hρ).ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact Finite.of_equiv _
    (QuotientGroup.quotientKerEquivOfSurjective _ (scalarHomRangeSnd_surjective hρ)).toEquiv

end Representation
