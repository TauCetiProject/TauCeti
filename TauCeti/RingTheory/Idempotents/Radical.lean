/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.Algebra.Ring.Idempotent.Units

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Polynomial.Semiconj

/-!
# The unipotent radical attached to an idempotent element

For an element `e` of a semiring `A` that is a compatible `k`-module, the upper-right blocks
`TauCeti.upperBlocks k e` are the elements `z : A` satisfying `e * z = z` and `z * e = 0`. They
form a `k`-submodule of square-zero elements. When `A` is a ring and `e` is idempotent, the map
`y ↦ 1 + e * y * (1 - e)` defines a group homomorphism
`IsIdempotentElem.radicalHom he : Multiplicative A →* Aˣ` whose range consists of the units
`u : Aˣ` with `(u : A) - 1 ∈ upperBlocks k e` (`IsIdempotentElem.mem_range_radicalHom_iff`). For
`A = Matrix n n k`, this recovers the unipotent radical of the parabolic subgroup of `GL n k`
stabilizing the image of `e`.

If `A` is a `k`-algebra and a polynomial `p(g)` in `g : A` is a projection onto the image of `e`
(`e * aeval g p = aeval g p` and `aeval g p * e = e`), then every two-sided translate
`x = u * g * u'` by elements of this unipotent radical is conjugate to `g` by the explicit
unipotent unit `he.radicalHom (ofAdd (aeval x p - aeval g p))`
(`IsIdempotentElem.semiconjBy_radicalHom_aeval_sub`).

The units commuting with an idempotent `e` of a ring, `(Submonoid.centralizer {e}).units` (for a
coordinate projector of matrices, the block diagonal invertible matrices), normalise the range `N`
of `he.radicalHom`. For `h` in the centralizer and `u ∈ N` the diagonal blocks
`e (h u) e + (1 - e) (h u) (1 - e)` recover `h`, so if `h u` lies in a subring containing `e`, so
does `h`.

## Main definitions

* `TauCeti.upperBlocks`: the submodule `{z | e * z = z ∧ z * e = 0}` of upper-right blocks.
* `IsIdempotentElem.radicalHom`: the homomorphism `y ↦ 1 + e * y * (1 - e)` into `Aˣ`.

## Main results

* `IsIdempotentElem.units_map_radicalHom`: ring homomorphisms carry `he.radicalHom` to the
  `radicalHom` of the image idempotent.
* `IsIdempotentElem.mem_range_radicalHom_iff`:
  `u ∈ he.radicalHom.range ↔ (u : A) - 1 ∈ upperBlocks k e`.
* `TauCeti.upperBlocks_eq_of_mul_eq` and `IsIdempotentElem.range_radicalHom_eq_of_mul_eq`:
  idempotents with the same image have the same upper-right blocks and the same unipotent radical.
* `IsIdempotentElem.continuous_radicalHom`: over a topological ring `A`, `he.radicalHom` is
  continuous.
* `TauCeti.aeval_sub_aeval_mem_upperBlocks`: if `e * (g * e) = g * e` and `x - g ∈ upperBlocks k e`,
  then `aeval x p - aeval g p ∈ upperBlocks k e` for every polynomial `p`.
* `TauCeti.semiconjBy_one_add_aeval_sub` and `IsIdempotentElem.semiconjBy_radicalHom_aeval_sub`:
  every translate of `g` by the unipotent radical is conjugate to `g` within the unipotent radical.
* `IsIdempotentElem.units_centralizer_le_normalizer`: the units commuting with `e` normalise the
  range of `radicalHom`.
* `IsIdempotentElem.mul_mul_add_mul_mul_of_mem_range` and `IsIdempotentElem.val_mem_of_mul_mem`:
  the diagonal blocks of `h u` recover `h`, so `h u ∈ S` implies `h ∈ S` for a subring `S`
  containing `e`.
* `IsIdempotentElem.radicalHom_sub_eq_idempotentConjUnit` and
  `IsIdempotentElem.semiconjBy_radicalHom_sub`: if the idempotents `e` and `f` have the same image
  (`e f = f`, `f e = e`), then the unit `1 + e - f` of `TauCeti.idempotentConjUnit` lies in the
  range of `radicalHom` and conjugates `e` to `f`.
* `IsIdempotentElem.radicalHom_sub_eq_of_semiconjBy`: an element `u` of the range of `radicalHom`
  is recovered from the conjugate `u e u⁻¹`.
* `IsIdempotentElem.isConj_mul_self_of_mem_range_radicalHom`: if `2` is invertible, every element
  of the range of `radicalHom` is conjugate to its square.

## References

* L. Alpöge, `New.upperBlocks`, `New.radicalHom`, and `New.semiconjBy_radicalHom_aeval_sub` in
  `src/Lib/General/LinearAlgebra/IdempotentRadical.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
* The centralizer results follow `New.blockDiagonalGroup`, `New.conj_mem_range_radicalHom`,
  `New.semiconjBy_radicalHom_sub`, `New.radicalHom_sub_eq` and
  `New.isConj_mul_self_of_mem_range_radicalHom` in
  `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
  descended from grh-lean, https://github.com/lsernau/grh-lean). Here the unipotent conjugator is
  Tau Ceti's `TauCeti.idempotentConjUnit`.
-/

public section

open Polynomial Multiplicative

namespace TauCeti

section UpperBlocks

variable {k A : Type*} [Semiring k] [Semiring A] [Module k A] [SMulCommClass k A A]
  [IsScalarTower k A A] {e : A}

variable (k e) in
/-- The upper-right blocks with respect to `e`: elements `z : A` with `e * z = z` and
`z * e = 0`. -/
def upperBlocks : Submodule k A where
  carrier := {z : A | e * z = z ∧ z * e = 0}
  add_mem' := by
    rintro y z ⟨hey, hye⟩ ⟨hez, hze⟩
    exact ⟨by rw [mul_add, hey, hez], by rw [add_mul, hye, hze, add_zero]⟩
  zero_mem' := ⟨mul_zero e, zero_mul e⟩
  smul_mem' := by
    rintro c z ⟨hez, hze⟩
    exact ⟨by rw [mul_smul_comm, hez], by rw [smul_mul_assoc, hze, smul_zero]⟩

/-- Membership characterization for `TauCeti.upperBlocks`. -/
@[simp]
theorem mem_upperBlocks_iff {z : A} : z ∈ upperBlocks k e ↔ e * z = z ∧ z * e = 0 :=
  Iff.rfl

/-- Every `y ∈ upperBlocks k e` annihilates any `z` with `e * z = z` on the left. -/
theorem mul_eq_zero_of_mem_upperBlocks {y z : A} (hy : y ∈ upperBlocks k e) (hz : e * z = z) :
    y * z = 0 := by
  rw [← hz, ← mul_assoc, (mem_upperBlocks_iff.mp hy).2, zero_mul]

/-- `upperBlocks k e` is stable under left multiplication by any `g` with `e * (g * e) = g * e`. -/
theorem mul_mem_upperBlocks_left {g z : A} (hg : e * (g * e) = g * e) (hz : z ∈ upperBlocks k e) :
    g * z ∈ upperBlocks k e := by
  obtain ⟨hez, hze⟩ := mem_upperBlocks_iff.mp hz
  exact mem_upperBlocks_iff.mpr ⟨by rw [← hez, ← mul_assoc g, ← mul_assoc, hg],
    by rw [mul_assoc, hze, mul_zero]⟩

/-- `upperBlocks k e` is stable under right multiplication by any `g` with `e * (g * e) = g * e`. -/
theorem mul_mem_upperBlocks_right {g z : A} (hg : e * (g * e) = g * e) (hz : z ∈ upperBlocks k e) :
    z * g ∈ upperBlocks k e := by
  obtain ⟨hez, -⟩ := mem_upperBlocks_iff.mp hz
  exact mem_upperBlocks_iff.mpr
    ⟨by rw [← mul_assoc, hez], by rw [mul_assoc, mul_eq_zero_of_mem_upperBlocks hz hg]⟩

/-- If `e * f = f` and `f * e = e`, for instance if `e` and `f` are idempotents with the same image,
then `e` and `f` have the same upper-right blocks. -/
theorem upperBlocks_eq_of_mul_eq {f : A} (hef : e * f = f) (hfe : f * e = e) :
    upperBlocks k e = upperBlocks k f := by
  have h_le {e f : A} (hef : e * f = f) (hfe : f * e = e) : upperBlocks k e ≤ upperBlocks k f := by
    intro z hz
    obtain ⟨hez, -⟩ := mem_upperBlocks_iff.mp hz
    exact mem_upperBlocks_iff.mpr
      ⟨by rw [← hez, ← mul_assoc, hfe], mul_eq_zero_of_mem_upperBlocks hz hef⟩
  exact le_antisymm (h_le hef hfe) (h_le hfe hef)

end UpperBlocks

end TauCeti

namespace IsIdempotentElem

open TauCeti

section Ring

variable {A : Type*} [Ring A] {e : A}

/-- For an idempotent `e`, `e * y * (1 - e)` lies in `upperBlocks k e`. -/
theorem mul_mul_one_sub_mem_upperBlocks {k : Type*} [Semiring k] [Module k A] [SMulCommClass k A A]
    [IsScalarTower k A A] (he : IsIdempotentElem e) (y : A) :
    e * y * (1 - e) ∈ upperBlocks k e :=
  mem_upperBlocks_iff.mpr ⟨by rw [← mul_assoc, ← mul_assoc, he.eq],
    by rw [mul_assoc, he.one_sub_mul_self, mul_zero]⟩

/-- The homomorphism `y ↦ 1 + e * y * (1 - e)` from `Multiplicative A` to `Aˣ`. -/
noncomputable def radicalHom (he : IsIdempotentElem e) : Multiplicative A →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun y := 1 + e * y.toAdd * (1 - e)
      map_one' := by rw [toAdd_one, mul_zero, zero_mul, add_zero]
      map_mul' y z := by
        have h_zero : e * y.toAdd * (1 - e) * (e * z.toAdd * (1 - e)) = 0 := by
          rw [mul_assoc (e * y.toAdd), ← mul_assoc (1 - e), ← mul_assoc (1 - e),
            he.one_sub_mul_self, zero_mul, zero_mul, mul_zero]
        rw [toAdd_mul]
        linear_combination (norm := noncomm_ring) -h_zero }

/-- Underlying ring element of `IsIdempotentElem.radicalHom`. -/
@[simp]
theorem coe_radicalHom (he : IsIdempotentElem e) (y : Multiplicative A) :
    (he.radicalHom y : A) = 1 + e * y.toAdd * (1 - e) := by
  rfl

-- Not `@[simp]`: `coe_radicalHom` rewrites the LHS, and `k` is not determined by it (`simpNF`).
/-- On an upper-right block `z ∈ upperBlocks k e`, `he.radicalHom (ofAdd z)` is `1 + z`. -/
theorem coe_radicalHom_of_mem {k : Type*} [Semiring k] [Module k A] [SMulCommClass k A A]
    [IsScalarTower k A A] (he : IsIdempotentElem e) {z : A} (hz : z ∈ upperBlocks k e) :
    (he.radicalHom (ofAdd z) : A) = 1 + z := by
  obtain ⟨hez, hze⟩ := mem_upperBlocks_iff.mp hz
  rw [coe_radicalHom, toAdd_ofAdd, hez, mul_sub, mul_one, hze, sub_zero]

-- Not `@[simp]`: `coe_radicalHom` rewrites the LHS (`simpNF`).
/-- Elements of `IsIdempotentElem.radicalHom he` fix `e` under left multiplication. -/
theorem coe_radicalHom_mul_self (he : IsIdempotentElem e) (y : Multiplicative A) :
    (he.radicalHom y : A) * e = e := by
  rw [coe_radicalHom, add_mul, one_mul, mul_assoc (e * y.toAdd), he.one_sub_mul_self, mul_zero,
    add_zero]

/-- **Naturality of `radicalHom`.** A ring homomorphism `f : A → B` carrying the idempotent `e` to
the idempotent `e'` carries `1 + e * y * (1 - e)` to `1 + e' * f y * (1 - e')`. -/
theorem units_map_radicalHom {B F : Type*} [Ring B] [FunLike F A B] [RingHomClass F A B]
    (he : IsIdempotentElem e) {e' : B} (he' : IsIdempotentElem e') (f : F) (hf : f e = e')
    (y : Multiplicative A) :
    Units.map (f : A →* B) (he.radicalHom y) = he'.radicalHom (ofAdd (f y.toAdd)) := by
  subst hf
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, coe_radicalHom, toAdd_ofAdd, map_add, map_mul,
    map_sub, map_one]

/-- A unit `u : Aˣ` lies in the range of `he.radicalHom` iff `(u : A) - 1 ∈ upperBlocks k e`. -/
theorem mem_range_radicalHom_iff {k : Type*} [Semiring k] [Module k A] [SMulCommClass k A A]
    [IsScalarTower k A A] (he : IsIdempotentElem e) {u : Aˣ} :
    u ∈ he.radicalHom.range ↔ (u : A) - 1 ∈ upperBlocks k e := by
  constructor
  · rintro ⟨y, rfl⟩
    simpa only [coe_radicalHom, add_sub_cancel_left] using
      he.mul_mul_one_sub_mem_upperBlocks (k := k) y.toAdd
  · intro hu
    refine ⟨ofAdd ((u : A) - 1), Units.ext ?_⟩
    rw [he.coe_radicalHom_of_mem hu, add_sub_cancel]

/-- Idempotents `e` and `f` with the same image (`e * f = f` and `f * e = e`) have the same
unipotent radical. -/
theorem range_radicalHom_eq_of_mul_eq (he : IsIdempotentElem e) {f : A} (hf : IsIdempotentElem f)
    (hef : e * f = f) (hfe : f * e = e) : he.radicalHom.range = hf.radicalHom.range := by
  ext u
  rw [he.mem_range_radicalHom_iff (k := ℕ), hf.mem_range_radicalHom_iff (k := ℕ),
    upperBlocks_eq_of_mul_eq hef hfe]

/-- Over a topological ring `A`, `IsIdempotentElem.radicalHom he` is continuous. -/
theorem continuous_radicalHom [TopologicalSpace A] [IsTopologicalRing A] (he : IsIdempotentElem e) :
    Continuous he.radicalHom := by
  have hval : Continuous fun y : Multiplicative A ↦ (he.radicalHom y : A) := by
    simp only [coe_radicalHom]
    exact continuous_const.add ((continuous_const.mul continuous_toAdd).mul continuous_const)
  exact Continuous.of_coeHom_comp hval

/-- If `e * (g * e) = g * e`, then translating `g` on both sides by elements of `he.radicalHom`
changes `g` by an element of `upperBlocks k e`. -/
theorem radicalHom_mul_mul_sub_mem_upperBlocks {k : Type*} [Semiring k] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (he : IsIdempotentElem e) {g : A}
    (hg : e * (g * e) = g * e) (y z : Multiplicative A) :
    (he.radicalHom y : A) * g * he.radicalHom z - g ∈ upperBlocks k e := by
  rw [coe_radicalHom, coe_radicalHom]
  set a : A := e * y.toAdd * (1 - e)
  set b : A := e * z.toAdd * (1 - e)
  have ha : a ∈ upperBlocks k e := he.mul_mul_one_sub_mem_upperBlocks y.toAdd
  have hgb : g * b ∈ upperBlocks k e :=
    mul_mem_upperBlocks_left hg (he.mul_mul_one_sub_mem_upperBlocks z.toAdd)
  have h_zero : a * (g * b) = 0 :=
    mul_eq_zero_of_mem_upperBlocks ha (mem_upperBlocks_iff.mp hgb).1
  have h_diff : (1 + a) * g * (1 + b) - g = a * g + g * b := by
    linear_combination (norm := noncomm_ring) h_zero
  rw [h_diff]
  exact add_mem (mul_mem_upperBlocks_right hg ha) hgb

end Ring

end IsIdempotentElem

namespace TauCeti

section Algebra

/-- If `e * aeval g p = aeval g p` and `aeval g p * e = e`, then `e * (g * e) = g * e`. -/
theorem mul_mul_eq_mul_of_aeval {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {e g : A} {p : k[X]} (h_range : e * aeval g p = aeval g p) (h_fix : aeval g p * e = e) :
    e * (g * e) = g * e := by
  have h_comm : g * aeval g p = aeval g p * g := by
    simpa only [aeval_eq_smeval] using (SemiconjBy.smeval_right (rfl : SemiconjBy g g g) p).eq
  have h_eq : g * e = aeval g p * (g * e) := by rw [← mul_assoc, ← h_comm, mul_assoc, h_fix]
  rw [h_eq, ← mul_assoc, h_range]

variable {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A] {e : A}

/-- If `e * (g * e) = g * e` and `x - g ∈ upperBlocks k e`, then `aeval x p - aeval g p` lies in
`upperBlocks k e` for every polynomial `p`. -/
theorem aeval_sub_aeval_mem_upperBlocks {g x : A} (hg : e * (g * e) = g * e)
    (hx : x - g ∈ upperBlocks k e) (p : k[X]) : aeval x p - aeval g p ∈ upperBlocks k e := by
  obtain ⟨hx_range, hx_ker⟩ := mem_upperBlocks_iff.mp hx
  have hx_image : SemiconjBy e (g * e) x := by
    rw [SemiconjBy]
    linear_combination (norm := noncomm_ring) hg - hx_ker
  have hg_quot : SemiconjBy (1 - e) g ((1 - e) * g) := by
    rw [SemiconjBy]
    linear_combination (norm := noncomm_ring) -hg
  have hx_quot : SemiconjBy (1 - e) x ((1 - e) * g) := by
    rw [SemiconjBy]
    linear_combination (norm := noncomm_ring) hg_quot.eq - hx_range
  have h_image : aeval x p * e = aeval g p * e := by
    simpa only [aeval_eq_smeval] using
      (hx_image.smeval_right p).eq.symm.trans (SemiconjBy.smeval_right hg p).eq
  have h_quot : (1 - e) * aeval x p = (1 - e) * aeval g p := by
    simpa only [aeval_eq_smeval] using
      (hx_quot.smeval_right p).eq.trans (hg_quot.smeval_right p).eq.symm
  refine mem_upperBlocks_iff.mpr ⟨?_, by rw [sub_mul, h_image, sub_self]⟩
  linear_combination (norm := noncomm_ring) -h_quot

/-- If `p(g)` is a projection onto the image of `e` and `x - g ∈ upperBlocks k e`, then
`1 + (aeval x p - aeval g p)` intertwines `x` and `g`. -/
theorem semiconjBy_one_add_aeval_sub {g x : A} {p : k[X]}
    (h_range : e * aeval g p = aeval g p) (h_fix : aeval g p * e = e)
    (hx : x - g ∈ upperBlocks k e) : SemiconjBy (1 + (aeval x p - aeval g p)) x g := by
  obtain ⟨heD, -⟩ := mem_upperBlocks_iff.mp
    (aeval_sub_aeval_mem_upperBlocks (mul_mul_eq_mul_of_aeval h_range h_fix) hx p)
  obtain ⟨hez, -⟩ := mem_upperBlocks_iff.mp hx
  have hg_comm : g * aeval g p = aeval g p * g := by
    simpa only [aeval_eq_smeval] using (SemiconjBy.smeval_right (rfl : SemiconjBy g g g) p).eq
  have hx_comm : x * aeval x p = aeval x p * x := by
    simpa only [aeval_eq_smeval] using (SemiconjBy.smeval_right (rfl : SemiconjBy x x x) p).eq
  have hze : (x - g) * aeval g p = 0 := mul_eq_zero_of_mem_upperBlocks hx h_range
  have hzD : (x - g) * (aeval x p - aeval g p) = 0 := mul_eq_zero_of_mem_upperBlocks hx heD
  have hez' : aeval g p * (x - g) = x - g := by rw [← hez, ← mul_assoc, h_fix]
  rw [SemiconjBy]
  linear_combination (norm := noncomm_ring) hg_comm - hx_comm + hze + hzD - hez'

end Algebra

end TauCeti

namespace IsIdempotentElem

open TauCeti

/-- If `e` is idempotent, `p(g)` is a projection onto its image, and `x = u * g * u'` with
`u, u'` in the image of `he.radicalHom`, then `he.radicalHom (ofAdd (aeval x p - aeval g p))`
conjugates `x` to `g`. -/
theorem semiconjBy_radicalHom_aeval_sub {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    {e : A} (he : IsIdempotentElem e) {g x : Aˣ} {p : k[X]}
    (h_range : e * aeval (g : A) p = aeval (g : A) p)
    (h_fix : aeval (g : A) p * e = e)
    (y z : Multiplicative A) (hx : x = he.radicalHom y * g * he.radicalHom z) :
    SemiconjBy (he.radicalHom (ofAdd (aeval (x : A) p - aeval (g : A) p))) x g := by
  have hg : e * ((g : A) * e) = g * e := mul_mul_eq_mul_of_aeval h_range h_fix
  have h_mem : (x : A) - g ∈ upperBlocks k e := by
    rw [hx, Units.val_mul, Units.val_mul]
    exact he.radicalHom_mul_mul_sub_mem_upperBlocks hg y z
  rw [← SemiconjBy.units_val_iff,
    he.coe_radicalHom_of_mem (aeval_sub_aeval_mem_upperBlocks hg h_mem p)]
  exact semiconjBy_one_add_aeval_sub h_range h_fix h_mem

section Centralizer

variable {A : Type*} [Ring A] {e : A}

/-- **The centralizer normalises the radical.** The units commuting with the idempotent `e`
normalise the range of `he.radicalHom`. -/
theorem units_centralizer_le_normalizer (he : IsIdempotentElem e) :
    (Submonoid.centralizer {e}).units ≤ Subgroup.normalizer (he.radicalHom.range : Set Aˣ) := by
  have h_conj {h u : Aˣ} (hh : h ∈ (Submonoid.centralizer {e}).units)
      (hu : u ∈ he.radicalHom.range) :
      h * u * h⁻¹ ∈ he.radicalHom.range := by
    rw [he.mem_range_radicalHom_iff (k := ℕ)] at hu ⊢
    have h_eq : ((h * u * h⁻¹ : Aˣ) : A) - 1 = h * ((u : A) - 1) * (h⁻¹ : Aˣ) := by
      simp [mul_sub, sub_mul]
    rw [h_eq]
    exact mul_mem_upperBlocks_right (he.mul_mul_eq_mul_of_commute
        (Submonoid.mem_units_centralizer_singleton_iff.1 (inv_mem hh)))
      (mul_mem_upperBlocks_left
        (he.mul_mul_eq_mul_of_commute (Submonoid.mem_units_centralizer_singleton_iff.1 hh)) hu)
  refine fun h hh ↦ Subgroup.mem_normalizer_iff.2 fun u ↦ ⟨h_conj hh, fun hu ↦ ?_⟩
  simpa [mul_assoc] using h_conj (inv_mem hh) hu

/-- For `h` commuting with the idempotent `e` and `u` in the range of `he.radicalHom`, the two
diagonal blocks of `h u` add up to `h`. -/
theorem mul_mul_add_mul_mul_of_mem_range (he : IsIdempotentElem e) {h u : Aˣ}
    (hh : h ∈ (Submonoid.centralizer {e}).units) (hu : u ∈ he.radicalHom.range) :
    e * ((h * u : Aˣ) : A) * e + (1 - e) * ((h * u : Aˣ) : A) * (1 - e) = h := by
  obtain ⟨h_left, h_right⟩ := mem_upperBlocks_iff.mp ((he.mem_range_radicalHom_iff (k := ℕ)).1 hu)
  have h_comm : (h : A) * e = e * h := (Submonoid.mem_units_centralizer_singleton_iff.1 hh).eq
  have h_fix : (u : A) * e = e := by linear_combination (norm := noncomm_ring) h_right
  have h_first : e * ((h : A) * u) * e = h * e := by
    rw [mul_assoc, mul_assoc, h_fix, h_comm, ← mul_assoc, he.eq]
  have h_second : (1 - e) * ((h : A) * u) = h * (1 - e) := by
    linear_combination (norm := noncomm_ring) h_comm * (u : A) - (h : A) * h_left
  rw [Units.val_mul, h_first, h_second, mul_assoc, he.one_sub.eq, ← mul_add, add_sub_cancel,
    mul_one]

/-- Let `S` be a subring containing the idempotent `e`, `h` a unit commuting with `e` and `u` in the
range of `he.radicalHom`. If `h u` lies in `S`, so does `h`. -/
theorem val_mem_of_mul_mem (he : IsIdempotentElem e) {S : Subring A} (heS : e ∈ S) {h u : Aˣ}
    (hh : h ∈ (Submonoid.centralizer {e}).units) (hu : u ∈ he.radicalHom.range)
    (hhu : ((h * u : Aˣ) : A) ∈ S) : (h : A) ∈ S := by
  have h_compl : 1 - e ∈ S := sub_mem (one_mem S) heS
  rw [← he.mul_mul_add_mul_mul_of_mem_range hh hu]
  apply_rules [add_mem, mul_mem]

/-- If the idempotents `e` and `f` have the same image (`e f = f` and `f e = e`), then
`he.radicalHom (ofAdd (e - f))` is the unit `1 + e - f` of `TauCeti.idempotentConjUnit`. -/
theorem radicalHom_sub_eq_idempotentConjUnit (he : IsIdempotentElem e) {f : A} (hef : e * f = f)
    (hfe : f * e = e) : he.radicalHom (ofAdd (e - f)) = idempotentConjUnit e f hef hfe := by
  have h_mem : e - f ∈ upperBlocks ℕ e :=
    mem_upperBlocks_iff.2 ⟨by rw [mul_sub, he.eq, hef], by rw [sub_mul, he.eq, hfe, sub_self]⟩
  ext
  rw [he.coe_radicalHom_of_mem h_mem, coe_idempotentConjUnit, add_sub_assoc]

/-- If the idempotents `e` and `f` have the same image (`e f = f` and `f e = e`), then the element
`he.radicalHom (ofAdd (e - f))` of the radical of `e` conjugates `e` to `f`. -/
theorem semiconjBy_radicalHom_sub (he : IsIdempotentElem e) {f : A} (hef : e * f = f)
    (hfe : f * e = e) : SemiconjBy (he.radicalHom (ofAdd (e - f)) : A) e f := by
  rw [SemiconjBy, he.radicalHom_sub_eq_idempotentConjUnit hef hfe, ← Units.mul_inv_eq_iff_eq_mul]
  exact idempotentConjUnit_mul_mul_inv e f hef hfe

/-- An element `u` of the unipotent radical of an idempotent `e` is determined by the conjugate
`f = u e u⁻¹`: it is `1 + e (e - f) (1 - e)`. -/
theorem radicalHom_sub_eq_of_semiconjBy (he : IsIdempotentElem e) {f : A} {u : Aˣ}
    (hu : u ∈ he.radicalHom.range) (h : SemiconjBy (u : A) e f) :
    he.radicalHom (ofAdd (e - f)) = u := by
  obtain ⟨y, rfl⟩ := hu
  -- `f u = u e = e`, so `f = e u⁻¹`, and `u⁻¹ = 1 - e y (1 - e)`.
  have hf : f = e * (he.radicalHom y⁻¹ : A) := by
    rw [map_inv, Units.eq_mul_inv_iff_mul_eq, ← h.eq, he.coe_radicalHom_mul_self]
  ext
  have h₁ : e * (e * y.toAdd * (1 - e)) = e * y.toAdd * (1 - e) := by
    rw [← mul_assoc, ← mul_assoc, he.eq]
  rw [coe_radicalHom, coe_radicalHom, toAdd_ofAdd, hf, coe_radicalHom, toAdd_inv]
  have h₂ : e - e * (1 + e * -y.toAdd * (1 - e)) = e * y.toAdd * (1 - e) := by
    rw [mul_neg, neg_mul, mul_add, mul_neg, h₁, mul_one]
    abel
  rw [h₂, h₁, mul_assoc (e * y.toAdd), he.one_sub.eq]

/-- If `2` is invertible, every element `m` of the range of `he.radicalHom` is conjugate to `m * m`,
by the unit `1 + e`. -/
theorem isConj_mul_self_of_mem_range_radicalHom [Invertible (2 : A)] (he : IsIdempotentElem e)
    {m : Aˣ} (hm : m ∈ he.radicalHom.range) : IsConj m (m * m) := by
  set c : A := ⅟2
  have h_two : e * c = c * e := ((Commute.ofNat_left 2 e).invOf_left).eq.symm
  have h_half : c + c = 1 := by rw [← mul_two]; exact invOf_mul_self 2
  have h_idem : e * e = e := he.eq
  have h_mem : (m : A) - 1 ∈ upperBlocks ℕ e := (he.mem_range_radicalHom_iff (k := ℕ)).1 hm
  obtain ⟨h_left, h_right⟩ := mem_upperBlocks_iff.mp h_mem
  have h_sq : ((m : A) - 1) * ((m : A) - 1) = 0 := mul_eq_zero_of_mem_upperBlocks h_mem h_left
  -- `1 + e` has the inverse `1 - e / 2`, and with `m = 1 + z` both `(1 + e) m` and `m² (1 + e)`
  -- equal `1 + e + 2 z`.
  have h_inv : (1 + e) * (1 - c * e) = 1 := by
    linear_combination (norm := noncomm_ring) -(h_two * e) - c * h_idem - h_half * e
  have h_inv' : (1 - c * e) * (1 + e) = 1 := by
    linear_combination (norm := noncomm_ring) -(c * h_idem) - h_half * e
  have h_semiconj : (1 + e) * (m : A) = m * m * (1 + e) := by
    linear_combination (norm := noncomm_ring) h_left - h_sq - ((m : A) + 1) * h_right
  exact isConj_iff.2 ⟨⟨1 + e, 1 - c * e, h_inv, h_inv'⟩,
    mul_inv_eq_iff_eq_mul.2 (Units.ext h_semiconj)⟩

end Centralizer

end IsIdempotentElem
