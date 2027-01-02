/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
import TauCeti.RingTheory.Teichmuller

/-!
# Lifts of Frobenius on complete local rings

Let `O` be a complete local ring with separably closed residue field of characteristic `p`, and
let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius of the residue field, with
`f ≠ 0`. This file finds elements of `O` on which `φ` acts in a prescribed way.

If the residue field is algebraically closed, then the Teichmüller lift of an element whose period
under `x ↦ x ^ (p ^ f)` is `n` has period `n` under `φ`. The equation `φ x = u x`, for a unit `u`,
says that `x` is fixed by the semilinear map `u⁻¹ φ` of the module `O`. If the maximal ideal of `O`
is finitely generated, it has a unit solution. More generally the equation `φ x = u x` for `u ∈
GLₙ(O)` has a solution `x ∈ GLₙ(O)`: its columns are a basis of `Oⁿ` of fixed vectors of the
semilinear map `u⁻¹ φ` (`LinearMap.exists_basis_isFixedPt_of_residue_eq_pow`).

## Main results

* `TauCeti.IsLocalRing.prime_of_residue_eq_pow`: the existence of a lift `φ` forces `p` to be prime.
* `TauCeti.IsLocalRing.maximalIdeal_pow_le_comap_of_residue_eq_pow`: a lift `φ` preserves the
  powers of the maximal ideal.
* `TauCeti.IsLocalRing.exists_linearMap_surjective_sub_id_of_residue_eq_pow`: if the maximal ideal
  `𝔪` is finitely generated, `φ - 1` is surjective on `𝔪 ^ n / 𝔪 ^ (n + 1)`.
* `TauCeti.IsLocalRing.exists_minimalPeriod_eq`: if the residue field is algebraically closed, `φ`
  has elements of every minimal period `n ≥ 1`.
* `TauCeti.IsLocalRing.exists_minimalPeriod_eq_of_injective`: so does every extension of `φ` to a
  ring containing `O`.
* `TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`: if the maximal ideal is finitely
  generated, every `u ∈ GLₙ(O)` is of the form `φ x * x⁻¹` for some `x ∈ GLₙ(O)`.
* `TauCeti.IsLocalRing.surjective_commutatorMap_generalLinearGroup_map`: equivalently, the Lang map
  `x ↦ x / φ x` of `GLₙ(O)` is surjective.
* `TauCeti.IsLocalRing.exists_units_map_eq_mul`: if the maximal ideal is finitely generated, every
  unit is of the form `φ x / x` for a unit `x`.
* `TauCeti.IsLocalRing.residue_eq_pow_of_algebraMap`: every extension of a lift of Frobenius to a
  local algebra with purely inseparable residue field extension is again a lift of Frobenius.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563, for Lang's
  theorem over the residue field.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for bases of fixed vectors of
  unit-root Frobenius modules.
-/

public section

open Function IsLocalRing Matrix
open scoped MatrixGroups

namespace TauCeti.IsLocalRing

/-- If an endomorphism `φ` of a local ring lifts the `p ^ f`-power map of the residue field, where
`p` is the characteristic of the residue field and `f ≠ 0`, then `p` is prime, that is, the residue
field does not have characteristic zero. -/
theorem prime_of_residue_eq_pow {O : Type*} [CommRing O] [IsLocalRing O] {p f : ℕ}
    [CharP (ResidueField O) p] {φ : O →+* O} (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) : p.Prime := by
  refine (CharP.char_is_prime_or_zero (ResidueField O) p).resolve_right ?_
  -- if `p = 0`, then `φ 0` reduces to `0 ^ 0 = 1`
  rintro rfl
  simpa [hf] using hφ 0

/-- If an endomorphism `φ` of a local ring lifts the `q`-power map of the residue field, then `φ`
maps every power of the maximal ideal into itself. -/
theorem maximalIdeal_pow_le_comap_of_residue_eq_pow {O F : Type*} [CommRing O] [IsLocalRing O]
    [FunLike F O O] [RingHomClass F O O] {φ : F} {q : ℕ}
    (hφ : ∀ x, residue O (φ x) = residue O x ^ q) (n : ℕ) :
    maximalIdeal O ^ n ≤ (maximalIdeal O ^ n).comap φ :=
  -- if `q = 0`, then `φ 0` reduces to `0 ^ 0 = 1`
  have hq : q ≠ 0 := fun h ↦ by simpa [h] using hφ 0
  Ideal.pow_le_comap_pow_of_le_comap φ (fun x hx ↦ by
    rw [Ideal.mem_comap, ← residue_eq_zero_iff, RingHom.coe_coe, hφ,
      (residue_eq_zero_iff x).2 hx, zero_pow hq]) n

/-- **`φ - 1` is surjective on the graded pieces.** Let `O` be a local ring with finitely generated
maximal ideal `𝔪` and separably closed residue field of characteristic `p`, and let `φ` be an
endomorphism of the `R`-algebra `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Then `φ`
induces an `R`-linear endomorphism `Φ` of `𝔪 ^ n / 𝔪 ^ (n + 1)`, viewed as an ideal of
`O / 𝔪 ^ (n + 1)`, and `Φ - 1` is surjective. -/
theorem exists_linearMap_surjective_sub_id_of_residue_eq_pow {R O : Type*} [CommRing R] [CommRing O]
    [IsLocalRing O] [Algebra R O] {p f : ℕ} [CharP (ResidueField O) p]
    [IsSepClosed (ResidueField O)] {φ : O →ₐ[R] O} (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (n : ℕ) :
    ∃ Φ : (maximalIdeal O ^ n).map (Ideal.Quotient.mk (maximalIdeal O ^ (n + 1))) →ₗ[R]
        (maximalIdeal O ^ n).map (Ideal.Quotient.mk (maximalIdeal O ^ (n + 1))),
      (∀ z, (Φ z : O ⧸ maximalIdeal O ^ (n + 1)) = Ideal.quotientMapₐ _ φ
        (maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 1)) z) ∧
          Surjective (Φ - LinearMap.id : _ →ₗ[R] _) := by
  have : Fact p.Prime := ⟨prime_of_residue_eq_pow (φ := φ.toRingHom) hf hφ⟩
  set I := maximalIdeal O ^ n
  set J := maximalIdeal O ^ (n + 1)
  let φJ : O ⧸ J →ₐ[R] O ⧸ J :=
    Ideal.quotientMapₐ J φ (maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 1))
  have hφJ (a : O) : φJ (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J (φ a) := by simp [φJ]
  have hN (z : I.map (Ideal.Quotient.mk J)) : φJ z ∈ I.map (Ideal.Quotient.mk J) := by
    obtain ⟨a, ha, haz⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 z.property
    rw [← haz, hφJ]
    exact Ideal.mem_map_of_mem _ (maximalIdeal_pow_le_comap_of_residue_eq_pow hφ n ha)
  -- `φJ` is a `φ`-semilinear endomorphism of the `O`-module `O / J`, which is killed by `J`
  let Ψ : O ⧸ J →ₛₗ[(φ : O →+* O)] O ⧸ J :=
    { toFun := φJ
      map_add' := map_add φJ
      map_smul' a z := by simp [Algebra.smul_def, φJ] }
  have : IsAdicComplete (maximalIdeal O) (O ⧸ J) := isAdicComplete_of_pow_smul_eq_bot
    (k := n + 1) (by simp [Ideal.smul_top_eq_map, J])
  have hI (z : O ⧸ J) :
      z ∈ (I • ⊤ : Submodule O (O ⧸ J)) ↔ z ∈ I.map (Ideal.Quotient.mk J) := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq]
  let N : Submodule R (O ⧸ J) := (I.map (Ideal.Quotient.mk J)).restrictScalars R
  -- `N` has the elements and the `R`-module structure of the ideal `I.map _` by definition, so its
  -- endomorphisms are those of that ideal
  refine ⟨(φJ.toLinearMap.comp N.subtype).codRestrict N hN, fun _ ↦ rfl, fun z ↦ ?_⟩
  obtain ⟨b, hb, hbz⟩ :=
    LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ Ψ n ((hI z).mpr z.property)
  -- the values of `Φ` and of `Ψ` are those of `φJ` by definition
  exact ⟨⟨b, (hI b).mp hb⟩, Subtype.ext hbz⟩

variable {O : Type*} [CommRing O] [IsLocalRing O] {p f : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]
  {φ : O →+* O}

section IsAlgClosed

variable [IsAlgClosed (ResidueField O)]

/-- **Elements of every period.** Let `O` be a complete local ring with algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power
Frobenius, with `f ≠ 0`. Then `φ` has an element of minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod φ x = n := by
  obtain ⟨ξ, hξ⟩ := IsSepClosed.exists_minimalPeriod_pow_eq (ResidueField O)
    (Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt) (by simp [hf]) hn
  have hφn (x : O) : residue O ((φ ^ n) x) = residue O x ^ p ^ (f * n) := by
    rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]
  have h𝔪 : maximalIdeal O ≤ (maximalIdeal O).comap (φ ^ n) :=
    Ideal.map_le_iff_le_comap.1 <| map_maximalIdeal_le_of_residue_eq
      (τ := iterateFrobenius (ResidueField O) p (f * n)) fun x ↦ by rw [hφn, iterateFrobenius_def]
  -- the sequence `x` of the `p ^ m`-th roots of `ξ`, whose Teichmüller lift has period `n`.
  -- `Perfection.teichmuller₀` is stated for quotients by ideals, so here `ξ`, and
  -- below `hφn w` and `hξ'`, are read in `O ⧸ maximalIdeal O`, which is `ResidueField O` by
  -- definition
  have : CharP (O ⧸ maximalIdeal O) p := inferInstanceAs (CharP (ResidueField O) p)
  have : PerfectRing (O ⧸ maximalIdeal O) p := inferInstanceAs (PerfectRing (ResidueField O) p)
  obtain ⟨x, hx⟩ := Perfection.coeff_surjective (surjective_frobenius (O ⧸ maximalIdeal O) p) 0 ξ
  have hT : residue O (Perfection.teichmuller₀ p (maximalIdeal O) x) = ξ := by
    rw [residue_def, Perfection.mk_teichmuller₀, hx]
  have hξ' : ξ ^ p ^ (f * n) = ξ := by
    simpa [hξ, IsPeriodicPt, IsFixedPt, pow_iterate, ← pow_mul] using
      isPeriodicPt_minimalPeriod (· ^ p ^ f) ξ
  have hmap : Perfection.map p (Ideal.quotientMap (maximalIdeal O) (φ ^ n) h𝔪) x = x := by
    -- an element of the perfection of a perfect ring is determined by its coefficient of index `0`
    have hid := PerfectionMap.id p (O ⧸ maximalIdeal O)
    have hcoeff (z) : hid.equiv.symm z = Perfection.coeff _ p 0 z := hid.comp_symm_equiv z
    refine hid.equiv.symm.injective ?_
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    rw [hcoeff, hcoeff, Perfection.coeff_map, hx, Ideal.quotientMap_mk]
    exact (hφn w).trans hξ'
  have hper := Perfection.teichmuller₀_map (φ ^ n) h𝔪 x
  rw [hmap, RingHom.coe_pow] at hper
  refine ⟨_, Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd hper.symm) ?_⟩
  have hsemi : Semiconj (residue O) φ (· ^ p ^ f) := hφ
  rw [← hξ, ← hT]
  exact hsemi.minimalPeriod_dvd _

/-- **Elements of every period in an extension.** Let `φ` be an endomorphism of a complete local
ring `O` as in `TauCeti.IsLocalRing.exists_minimalPeriod_eq`, and let `σ` extend `φ` along an
injective ring homomorphism `i : O → L`, for instance to the fraction field. Then `σ` has an element
of minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq_of_injective {L : Type*} [Semiring L] {i : O →+* L}
    (hi : Injective i) {σ : L → L} (hσ : ∀ x, σ (i x) = i (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, minimalPeriod σ y = n := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_eq hf hφ hn
  have h : Semiconj i φ σ := fun x ↦ (hσ x).symm
  exact ⟨i x, (h.minimalPeriod_eq_of_injective hi x).trans hx⟩

end IsAlgClosed

variable [IsSepClosed (ResidueField O)]

omit [Fact p.Prime] in
/-- **Lang's theorem for `GLₙ` over a complete local ring.** Let `O` be a complete local ring with
finitely generated maximal ideal and separably closed residue field of characteristic `p`, and let
`φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, acting
entrywise on matrices. For every `u ∈ GLₙ(O)` there is `x ∈ GLₙ(O)` with `φ x = u x`. -/
theorem exists_generalLinearGroup_map_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (u : GL n O) : ∃ x : GL n O, GeneralLinearGroup.map φ x = u * x := by
  have : Fact p.Prime := ⟨prime_of_residue_eq_pow hf hφ⟩
  -- the semilinear map `x ↦ u⁻¹ φ(x)` of `Oⁿ`; its range contains the columns of `u⁻¹`
  let Ψ : (n → O) →ₛₗ[φ] (n → O) := (↑u⁻¹ : Matrix n n O).mulVecSemilinear φ
  have hΨ : Submodule.span O (Set.range Ψ) = ⊤ := by
    rw [eq_top_iff, ← GeneralLinearGroup.span_range_col_eq_top u⁻¹]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun j ↦
      ⟨Pi.single j 1, Matrix.mulVecSemilinear_single_one φ _ j⟩)
  -- the columns of a solution are a basis of fixed vectors
  obtain ⟨b, hb⟩ := Ψ.exists_basis_isFixedPt_of_residue_eq_pow h𝔪 hf hφ hΨ
  obtain ⟨b', hb'⟩ : ∃ b' : Module.Basis n O (n → O), ∀ j, IsFixedPt Ψ (b' j) :=
    ⟨b.reindex (Fintype.equivFinOfCardEq (Module.finrank_pi O).symm).symm, fun j ↦ by
      rw [b.reindex_apply]
      exact hb _⟩
  let e := Pi.basisFun O n
  have hcol (j : n) : (e.toMatrix b').col j = b' j := by
    ext i
    simp [e, Module.Basis.toMatrix_apply]
  refine ⟨⟨e.toMatrix b', b'.toMatrix e, e.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip e⟩, eq_mul_of_inv_mul_eq (Units.ext (Matrix.ext_col fun j ↦ ?_))⟩
  -- column `j` of `u⁻¹ φ(x)` is `Ψ` of column `j` of `x`
  rw [Units.val_mul, Matrix.col_mul_eq_mulVec_col, GeneralLinearGroup.val_map_apply, Matrix.col_map,
    hcol, ← Matrix.mulVecSemilinear_apply]
  exact (hb' j).eq

omit [Fact p.Prime] in
/-- **Surjectivity of the Lang map of `GLₙ`.** Under the hypotheses of
`TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`, every element of `GLₙ(O)` is of the form
`x / φ x`. -/
theorem surjective_commutatorMap_generalLinearGroup_map (n : Type*) [Fintype n] [DecidableEq n]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) :
    Surjective (MonoidHom.commutatorMap (GeneralLinearGroup.map (n := n) φ)) := fun u ↦ by
  obtain ⟨x, hx⟩ := exists_generalLinearGroup_map_eq_mul h𝔪 hf hφ u⁻¹
  exact ⟨x, by simp [MonoidHom.commutatorMap_apply, hx, div_eq_mul_inv]⟩

omit [Fact p.Prime] in
/-- **Lang's theorem for units.** Let `O` be a complete local ring with finitely generated maximal
ideal and separably closed residue field of characteristic `p`, and let `φ` be an endomorphism
of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For every unit `u` there is a unit `x`
with `φ x = u x`. -/
theorem exists_units_map_eq_mul (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (u : Oˣ) : ∃ x : Oˣ, φ x = u * x := by
  -- the determinant of a solution for `1 × 1` matrices
  obtain ⟨x, hx⟩ := exists_generalLinearGroup_map_eq_mul (n := Unit) h𝔪 hf hφ
    (GeneralLinearGroup.scalar Unit u)
  exact ⟨GeneralLinearGroup.det x,
    by simpa using congrArg (fun y ↦ (GeneralLinearGroup.det y : O)) hx⟩

/-- **Extensions of Frobenius lifts are Frobenius lifts.** Let `S` be a local algebra over a local
ring `R`, such that `R → S` is a local homomorphism and the extension of residue fields is purely
inseparable. If an endomorphism `σ` of `R` lifts the `p ^ f`-power map of the residue field, so does
every endomorphism `φ'` of `S` that extends `σ`. This applies to every integral local algebra over a
local ring with separably closed residue field. -/
theorem residue_eq_pow_of_algebraMap {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [IsPurelyInseparable (ResidueField R) (ResidueField S)] {p f : ℕ} {σ : R →+* R}
    (hσ : ∀ r, residue R (σ r) = residue R r ^ p ^ f) {φ' : S →+* S}
    (hφ' : ∀ r, φ' (algebraMap R S r) = algebraMap R S (σ r)) (s : S) :
    residue S (φ' s) = residue S s ^ p ^ f := by
  let q := ringExpChar (ResidueField R)
  have := expChar_of_injective_algebraMap (algebraMap (ResidueField R) (ResidueField S)).injective q
  -- Some `q ^ n`-th power of the residue class of an element of `S` comes from `R`.
  have hpow (s : S) : ∃ (n : ℕ) (r : R), residue S (algebraMap R S r) = residue S s ^ q ^ n := by
    obtain ⟨n, r, hr⟩ := IsPurelyInseparable.pow_mem (ResidueField R) q (residue S s)
    obtain ⟨r, rfl⟩ := residue_surjective r
    exact ⟨n, r, by rw [← ResidueField.algebraMap_residue, hr]⟩
  have hres (r : R) : residue S (φ' (algebraMap R S r)) = residue S (algebraMap R S r) ^ p ^ f := by
    rw [hφ', ← ResidueField.algebraMap_residue, hσ, map_pow, ResidueField.algebraMap_residue]
  have hpf : p ^ f ≠ 0 := fun h ↦ by simpa [h] using hσ 0
  -- `φ'` is local: suppose that `φ' x` is a unit and `x` is not. Let `r` have the residue class of
  -- `φ' x ^ q ^ n`. Then `x ^ (q ^ n * p ^ f) - r` is a unit, and its image under `φ'` is not.
  have : IsLocalHom φ' := ⟨fun x hx ↦ by
    by_contra hx'
    rw [← residue_ne_zero_iff_isUnit, not_not] at hx'
    obtain ⟨n, r, hr⟩ := hpow (φ' x)
    have hy : IsUnit (x ^ (q ^ n * p ^ f) - algebraMap R S r) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, map_pow, hx', hr,
        zero_pow (mul_ne_zero (pow_ne_zero n (expChar_pos (ResidueField S) q).ne') hpf), zero_sub]
      exact neg_ne_zero.2 (pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).2 hx))
    refine (residue_ne_zero_iff_isUnit _).2 (hy.map φ') ?_
    rw [map_sub, map_sub, hres, hr, map_pow, map_pow, pow_mul, sub_self]⟩
  -- `q ^ n`-th roots are unique.
  obtain ⟨n, r, hr⟩ := hpow s
  have hs := congrArg (ResidueField.map φ') hr
  rw [map_pow, ResidueField.map_residue, ResidueField.map_residue, hres, hr] at hs
  refine iterateFrobenius_inj (ResidueField S) q n ?_
  rw [iterateFrobenius_def, iterateFrobenius_def, ← hs, pow_right_comm]

end TauCeti.IsLocalRing
