/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.GroupTheory.Divisible
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Prod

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
* `TauCeti.normGroup`: the image of the norm on units of an algebra.

## Main results

* `TauCeti.Algebra.unitsMap_norm_eq_normUnits`: `TauCeti.Algebra.normUnits` is `Units.map` of the
  norm, for passing between the two forms.
* `TauCeti.Algebra.normUnits_eq_one_of_not_module_finite`: the norm is trivial if the algebra is not
  module-finite.
* `Function.Surjective.normUnits`: the norm on units is surjective if the norm is.
* `TauCeti.mem_normGroup_of_norm_eq` accepts a norm witness that need not be given as a unit.
* `TauCeti.normGroup_eq_bot_of_not_exists_basis` gives the trivial group if `L` has no finite
  basis over `K`, in particular if `L/K` is not finite
  (`TauCeti.normGroup_eq_bot_of_not_module_finite`).
* `TauCeti.normGroup_eq_top_iff` characterizes the full norm group by surjectivity on units.
* In a free algebra, powers by the rank are norms (`TauCeti.pow_finrank_mem_normGroup`), also after
  base change. For any algebra, base change sends norms to norms
  (`TauCeti.map_normGroup_le_normGroup_baseChange`). So an element with a root of this degree in the
  new base ring becomes a norm (`TauCeti.map_mem_normGroup_baseChange_of_pow_eq`).
* `TauCeti.normGroup_eq_top_of_isRootableBy`: the full group for a nonzero finite free algebra when
  the units of the base are divisible.
* `TauCeti.map_normUnits_normGroup`: in a tower of free algebras `B/A/R`, the norm from `A` to `R`
  sends the norm group of `B/A` onto that of `B/R`. Hence
  `TauCeti.normGroup_le_normGroup_of_isScalarTower`.
-/

public section

namespace TauCeti

variable (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]

/-- **The norm as a homomorphism of unit groups.** The norm of a unit is a unit, because the norm
is multiplicative; this is `Algebra.norm R` read as a map `Sˣ →* Rˣ`. -/
noncomputable def Algebra.normUnits : Sˣ →* Rˣ :=
  Units.map (Algebra.norm R : S →* R)

/-- The map induced on units by the norm is `TauCeti.Algebra.normUnits`. -/
theorem Algebra.unitsMap_norm_eq_normUnits :
    Units.map (Algebra.norm R : S →* R) = Algebra.normUnits R :=
  (rfl)

/-- The value underlying `TauCeti.Algebra.normUnits` is the ordinary norm. -/
@[simp]
theorem Algebra.coe_normUnits (x : Sˣ) : (Algebra.normUnits R x : R) = Algebra.norm R (x : S) := by
  simp [Algebra.normUnits]

variable {R} in
/-- The norm on the units of an algebra that is not module-finite is trivial. -/
theorem Algebra.normUnits_eq_one_of_not_module_finite (h : ¬Module.Finite R S) (x : Sˣ) :
    Algebra.normUnits R x = 1 :=
  Units.ext (by simp [Algebra.norm_eq_one_of_not_module_finite h])

/-- **The norm of a scalar.** In a free `R`-algebra `S`, the norm of a unit `a` of `R`, viewed in
`S`, is `a ^ finrank R S`. -/
@[simp]
theorem Algebra.normUnits_unitsMap_algebraMap [Module.Free R S] (a : Rˣ) :
    Algebra.normUnits R (Units.map (algebraMap R S : R →* S) a) = a ^ Module.finrank R S :=
  Units.ext <| by simp

/-- The norm on units of the extension `R` of `R` is the identity. -/
@[simp]
theorem Algebra.normUnits_self (a : Rˣ) : Algebra.normUnits R a = a :=
  Units.ext <| by simp [Algebra.norm_self]

/-- **Transitivity of the norm on units.** In a tower `B/A/R` of free algebras, the norm from `B`
to `R` is the norm from `A` to `R` after the norm from `B` to `A`. -/
theorem Algebra.normUnits_comp_normUnits {A B : Type*} [CommRing A] [Ring B] [Algebra R A]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Free R A] [Module.Free A B] :
    (Algebra.normUnits R : Aˣ →* Rˣ).comp (Algebra.normUnits A : Bˣ →* Aˣ) =
      Algebra.normUnits R :=
  MonoidHom.ext fun y ↦ Units.ext (by simp [Algebra.norm_norm])

section NormGroup

variable (K L : Type*) [CommRing K] [Ring L] [Algebra K L]

/-- The image of the norm on units, which is trivial if the algebra is not module-finite. -/
noncomputable def normGroup : Subgroup Kˣ :=
  (Algebra.normUnits K : Lˣ →* Kˣ).range

/-- The norm group is the range of the norm on units. -/
theorem normGroup_def :
    normGroup K L = (Algebra.normUnits K : Lˣ →* Kˣ).range :=
  (rfl)

/-- The `ℤ`-module structure of the additive group `Kˣ / N(Lˣ)`. Instance search does not find it by
itself, because it does not unify the two forms of the group structure on `Kˣ`. -/
noncomputable instance instModuleIntAdditiveUnitsQuotientNormGroup :
    Module ℤ (Additive (Kˣ ⧸ normGroup K L)) :=
  AddCommGroup.toIntModule (Additive (Kˣ ⧸ normGroup K L))

variable {K L} in
/-- The norm group is the whole unit group exactly when the norm on units is surjective. -/
theorem normGroup_eq_top_iff :
    normGroup K L = ⊤ ↔ Function.Surjective (Algebra.normUnits K : Lˣ →* Kˣ) :=
  MonoidHom.range_eq_top

variable {K L} in
/-- The norm group of an algebra with no finite basis is trivial, since the norm is then
identically one. -/
theorem normGroup_eq_bot_of_not_exists_basis
    (h : ¬ ∃ s : Finset L, Nonempty (Module.Basis s K L)) : normGroup K L = ⊥ := by
  rw [normGroup_def, MonoidHom.range_eq_bot_iff]
  exact MonoidHom.ext fun x ↦ Units.ext (by simp [Algebra.norm_eq_one_of_not_exists_basis K h])

variable {K L} in
/-- The norm group of an algebra that is not module-finite is trivial. -/
theorem normGroup_eq_bot_of_not_module_finite (h : ¬ Module.Finite K L) : normGroup K L = ⊥ :=
  normGroup_eq_bot_of_not_exists_basis fun ⟨_, ⟨b⟩⟩ ↦ h (.of_basis b)

variable {K L} in
/-- An element of `Kˣ` lies in the norm group exactly when it is the norm of a unit of `L`. The low
priority lets `simp` first close evident memberships such as `normUnits_mem_normGroup`. -/
@[simp low]
theorem mem_normGroup_iff {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.norm K (y : L) = x := by
  simp [normGroup, Units.ext_iff]

variable {K L} in
/-- A unit represented by the norm already lies in the norm image on units. -/
theorem mem_normGroup_of_norm_eq {a : Kˣ} {x : L} (hx : Algebra.norm K x = a) :
    a ∈ normGroup K L := by
  by_cases h : ∃ s : Finset L, Nonempty (Module.Basis s K L)
  · obtain ⟨s, ⟨b⟩⟩ := h
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    have hu := (Algebra.isUnit_norm_iff (R := K) (x := x)).mp (by rw [hx]; exact a.isUnit)
    exact mem_normGroup_iff.mpr ⟨hu.unit, by rw [hu.unit_spec, hx]⟩
  · rw [Algebra.norm_eq_one_of_not_exists_basis K h] at hx
    exact Units.val_eq_one.mp hx.symm ▸ Subgroup.one_mem _

/-- If the norm of an algebra is surjective, so is the norm on units. -/
theorem _root_.Function.Surjective.normUnits {K L : Type*} [CommRing K] [Ring L]
    [Algebra K L] (h : Function.Surjective (Algebra.norm K : L → K)) :
    Function.Surjective (Algebra.normUnits K : Lˣ →* Kˣ) :=
  normGroup_eq_top_iff.1 <| top_unique fun a _ ↦ (h a).elim fun _ ↦ mem_normGroup_of_norm_eq

/-- **The norm of the split algebra `K × K` is onto**: `(a, 1)` has norm `a`. -/
@[simp]
theorem normGroup_prod_self (K : Type*) [CommRing K] : normGroup K (K × K) = ⊤ :=
  top_unique fun a _ ↦ mem_normGroup_of_norm_eq (x := (a.val, 1)) (by simp [Algebra.norm_prod])

variable {K L} in
/-- An element of `Kˣ` lies in the norm group exactly when it is `Algebra.normUnits K y` for a
unit `y` of `L`. -/
theorem mem_normGroup_iff_exists_normUnits {x : Kˣ} :
    x ∈ normGroup K L ↔ ∃ y : Lˣ, Algebra.normUnits K y = x :=
  Iff.rfl

/-- The norm of a unit of `L` lies in the norm group `N_{L/K}(Lˣ)`. -/
@[simp]
theorem normUnits_mem_normGroup (y : Lˣ) :
    Algebra.normUnits K y ∈ normGroup K L :=
  ⟨y, rfl⟩

variable {K} in
/-- In a free algebra, the `finrank`-th power of a base unit is the norm of that scalar. -/
@[simp]
theorem pow_finrank_mem_normGroup [Module.Free K L] (a : Kˣ) :
    a ^ Module.finrank K L ∈ normGroup K L :=
  ⟨Units.map (algebraMap K L : K →* L) a, Algebra.normUnits_unitsMap_algebraMap K a⟩

variable {K L} in
/-- If the rank of a free algebra divides `n`, every `n`-th power of a base unit is a norm. -/
theorem range_powMonoidHom_le_normGroup [Module.Free K L] {n : ℕ} (hn : Module.finrank K L ∣ n) :
    (powMonoidHom n : Kˣ →* Kˣ).range ≤ normGroup K L := by
  refine (range_powMonoidHom_le_of_dvd hn).trans ?_
  rintro _ ⟨a, rfl⟩
  exact pow_finrank_mem_normGroup L a

/-- A free algebra has full norm group if taking powers by its rank is surjective on units. -/
theorem normGroup_eq_top_of_surjective_pow_finrank [Module.Free K L]
    (h : Function.Surjective (fun a : Kˣ ↦ a ^ Module.finrank K L)) : normGroup K L = ⊤ :=
  top_unique fun a _ ↦ (h a).elim fun x hx ↦ hx ▸ pow_finrank_mem_normGroup L x

variable {K L} in
/-- Every unit is a norm in a free algebra of rank one. -/
theorem normGroup_eq_top_of_finrank_eq_one [Module.Free K L] (h : Module.finrank K L = 1) :
    normGroup K L = ⊤ :=
  normGroup_eq_top_of_surjective_pow_finrank K L (by simp [h, Function.Surjective])

/-- The identity extension has the whole unit group as its norm group. -/
@[simp]
theorem normGroup_self (K : Type*) [CommRing K] : normGroup K K = ⊤ :=
  top_unique fun a _ ↦ ⟨a, Algebra.normUnits_self K a⟩

/-- If the unit group is divisible, every unit is a norm from any nonzero finite free algebra.
For example, this applies over an algebraically closed field. -/
@[simp]
theorem normGroup_eq_top_of_isRootableBy [IsRootableBy Kˣ ℕ] [Nontrivial L] [Module.Free K L]
    [Module.Finite K L] : normGroup K L = ⊤ := by
  have : Nontrivial K := (algebraMap K L).domain_nontrivial
  exact normGroup_eq_top_of_surjective_pow_finrank K L
    (IsRootableBy.surjective_pow Kˣ ℕ ((Module.finrank_pos_iff_of_free K L).mpr ‹_›).ne')

end NormGroup

/-- **The norm group in a tower.** In a tower of free algebras `B/A/R`, the norms from `B` to `R`
are exactly the norms from `A` to `R` of the norms from `B` to `A`. -/
@[simp]
theorem map_normUnits_normGroup (R : Type*) {A B : Type*} [CommRing R] [CommRing A] [Ring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Free R A]
    [Module.Free A B] : (normGroup A B).map (Algebra.normUnits R) = normGroup R B := by
  rw [normGroup_def, normGroup_def, ← MonoidHom.range_comp, Algebra.normUnits_comp_normUnits]

/-- In a tower of free algebras `B/A/R`, every norm from `B` to `R` is a norm from `A` to `R`. -/
theorem normGroup_le_normGroup_of_isScalarTower {R A B : Type*} [CommRing R] [CommRing A] [Ring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.Free R A]
    [Module.Free A B] : normGroup R B ≤ normGroup R A := by
  rw [← map_normUnits_normGroup R (A := A), normGroup_def R A]
  exact Subgroup.map_le_range _ _

/-- For a `K`-algebra map from a field `M` to `L`, every norm from `L` is a norm from `M`. -/
theorem _root_.AlgHom.normGroup_le_normGroup {K L M : Type*} [Field K] [CommRing L] [Field M]
    [Algebra K L] [Algebra K M] (f : M →ₐ[K] L) : normGroup K L ≤ normGroup K M := by
  let _ : Algebra M L := f.toRingHom.toAlgebra
  exact normGroup_le_normGroup_of_isScalarTower

section BaseChange

open scoped TensorProduct

variable (S)

/-- **Norms base change to norms.** For an `R`-algebra `S` and a commutative `R`-algebra `F`, the
image in `Fˣ` of the norm of a unit of `S` is the norm of a unit of `F ⊗[R] S`. If `S` has no
finite basis over `R`, its norm is identically one and only `1` is claimed to be a norm. -/
theorem map_normGroup_le_normGroup_baseChange (F : Type*) [CommRing F] [Algebra R F] :
    (normGroup R S).map (Units.map (algebraMap R F).toMonoidHom) ≤ normGroup F (F ⊗[R] S) := by
  by_cases h : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  · obtain ⟨s, ⟨b⟩⟩ := h
    have := Module.Free.of_basis b
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact mem_normGroup_of_norm_eq (x := 1 ⊗ₜ (y : S)) (by simp [Algebra.norm_baseChange_tmul])
  · rw [normGroup_eq_bot_of_not_exists_basis h, Subgroup.map_bot]
    exact bot_le

/-- **Powers by the rank are norms after base change.** For a free `R`-algebra `S`, every
`Module.finrank R S`-th power of a unit of `F` is the norm of a unit of `F ⊗[R] S`. -/
theorem range_powMonoidHom_le_normGroup_baseChange [Module.Free R S] (F : Type*) [CommRing F]
    [Algebra R F] :
    (powMonoidHom (Module.finrank R S) : Fˣ →* Fˣ).range ≤ normGroup F (F ⊗[R] S) := by
  nontriviality F
  have : Nontrivial R := (algebraMap R F).domain_nontrivial
  exact range_powMonoidHom_le_normGroup (by rw [Module.finrank_baseChange])

/-- If `S` is a free `R`-algebra of rank `n`, then an element of `Rˣ` that has an `n`-th root in
a commutative `R`-algebra `F` is a norm from the base change `F ⊗ S`. -/
theorem map_mem_normGroup_baseChange_of_pow_eq [Module.Free R S] {F : Type*} [CommRing F]
    [Algebra R F] {n : ℕ} (hn : Module.finrank R S = n) {a : Rˣ} {x : F}
    (hx : x ^ n = algebraMap R F a) :
    Units.map (algebraMap R F : R →* F) a ∈ normGroup F (F ⊗[R] S) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have h1 : Units.map (algebraMap R F : R →* F) a = 1 := Units.ext (by simpa using hx.symm)
    exact h1 ▸ one_mem _
  have hu : IsUnit x := (isUnit_pow_iff hn0).mp (hx ▸ a.isUnit.map (algebraMap R F))
  refine range_powMonoidHom_le_normGroup_baseChange R S F ⟨hu.unit, Units.ext ?_⟩
  simpa [hn] using hx

end BaseChange

end TauCeti
