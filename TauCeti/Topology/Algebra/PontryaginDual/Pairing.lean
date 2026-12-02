/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.PontryaginDual
import TauCeti.Algebra.Group.AddChar.Basic

/-!
# Pontryagin self-duality of a vector space through a pairing

Let `F` be a topological field, `ψ` a nontrivial continuous additive character of `F` with values
in the unit circle, `V` a topological `F`-vector space and `B : V × V → F` a continuous bilinear
pairing. Every `y : V` gives the continuous character `x ↦ ψ (B x y)` of `V`; this is the map
`AddChar.pairingDual ψ B : Multiplicative V →* PontryaginDual (Multiplicative V)`. It is the
bilinear case of `AddChar.addPairingDual`, defined for any pairing `B : V →+ V →+ R` additive in
both variables and a character `ψ` of an additive group `R`; when `V` is locally compact and
σ-compact and `AddChar.addPairingDual` is bijective, it is an isomorphism of topological groups
(`AddChar.addPairingContinuousMulEquiv`). The ring case `B (x, y) = x y` is in
`TauCeti.Topology.Algebra.PontryaginDual.MulShift`.

This file reduces the Pontryagin self-duality of `V` to the case `V = F` of the field itself:

* `pairingDual` is continuous for the compact-open topology on the dual
  (`AddChar.continuous_pairingDual`);
* it is injective when `ψ` is nontrivial and `B` is nondegenerate in its second variable, that
  is, `y ↦ B (·, y)` is injective (`AddChar.pairingDual_injective`);
* if every continuous character of `F` is `x ↦ ψ (a x)` for some `a : F`, `V` is finite
  dimensional and `y ↦ B (·, y)` is surjective onto the dual space, then every continuous
  character of `V` is `x ↦ ψ (B x y)` for some `y` (`AddChar.pairingDual_surjective`). On a basis
  `e` of `V` the character restricts to characters `t ↦ χ (t • eᵢ)` of `F`, which are
  `t ↦ ψ (aᵢ t)`; so `χ = ψ ∘ ℓ` for the linear form `ℓ` with `ℓ (eᵢ) = aᵢ`, and `ℓ = B (·, y)`.
  In finite dimension injectivity of `y ↦ B (·, y)` gives surjectivity, so `pairingDual` is then
  bijective (`AddChar.pairingDual_bijective`);
* over a commutative topological ring `R` in place of `F`, the same holds for a finite free
  `R`-module `V`, a character `ψ` that is primitive (`ψ (a ·) ≠ 1` for `a ≠ 0`) and a pairing for
  which `y ↦ B (·, y)` is a bijection onto the dual module
  (`AddChar.pairingDual_injective_of_isPrimitive`, `AddChar.pairingDual_bijective_of_isPrimitive`;
  `AddChar.pairingDual_surjective` is stated in this generality), and a bijective `pairingDual` on
  a locally compact σ-compact `V` is an isomorphism of topological groups
  (`AddChar.pairingContinuousMulEquivOfBijective`);
* when moreover `V` is locally compact and σ-compact, `pairingDual` is an isomorphism of
  topological groups (`AddChar.pairingContinuousMulEquiv`), by the open mapping theorem for
  locally compact groups (`MonoidHom.isOpenMap_of_sigmaCompact`). This applies to `V` with its
  module topology over a locally compact σ-compact field
  (`AddChar.pairingContinuousMulEquivOfModuleTopology`).

A continuous additive character `χ` of an additive monoid `A` is an element
`AddChar.toPontryaginDual χ hχ` of the Pontryagin dual of `Multiplicative A`, and every element of
the dual arises in this way from `PontryaginDual.toAddChar`.

For the field itself, if every continuous character is `ψ (a ·)` for some `a`, then `a` is unique
as soon as `ψ` is nontrivial (`AddChar.existsUnique_eq_mulShift_of_exists`).

## Main definitions

* `AddChar.toPontryaginDual`, `PontryaginDual.toAddChar`: a continuous additive character of `A`
  as an element of the Pontryagin dual of `Multiplicative A`, and back.
* `AddChar.addPairingDual`: `y ↦ (x ↦ ψ (B x y))` for a biadditive pairing `B`.
* `AddChar.addPairingContinuousMulEquiv`: `addPairingDual` as an isomorphism of topological groups,
  when it is bijective and `V` is locally compact and σ-compact.
* `AddChar.pairingDual`: `y ↦ (x ↦ ψ (B x y))` for a bilinear pairing `B`.
* `AddChar.pairingContinuousMulEquivOfBijective`: `pairingDual` as an isomorphism of topological
  groups, when it is bijective and `V` is locally compact and σ-compact.
* `AddChar.pairingContinuousMulEquiv`: the topological isomorphism of `V` onto its Pontryagin dual.
* `AddChar.pairingContinuousMulEquivOfModuleTopology`: the same for `V` finite dimensional with its
  module topology.

## Main results

* `AddChar.pairingDual_injective`, `AddChar.pairingDual_surjective`,
  `AddChar.pairingDual_bijective`: `pairingDual` is bijective.
* `AddChar.isOpenMap_pairingDual`: `pairingDual` is open.
* `AddChar.existsUnique_eq_mulShift_of_exists`: uniqueness of `a` with `χ = ψ (a ·)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2, Lemma 2.2.1.
* A. Weil, *Basic Number Theory*, Chapter II, §5, Theorem 3.
-/

public section

noncomputable section

open Function Topology

namespace AddChar

/-- **Uniqueness of the multiplier.** For a nontrivial character `ψ` of a field, a character of
the form `ψ (a ·)` determines `a`. -/
theorem existsUnique_eq_mulShift_of_exists {F : Type*} [Field F] {ψ : AddChar F Circle}
    (h1 : ψ ≠ 1) {χ : AddChar F Circle} (h : ∃ a, χ = ψ.mulShift a) :
    ∃! a, χ = ψ.mulShift a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, rfl, fun b hb ↦ (to_mulShift_inj_of_isPrimitive (IsPrimitive.of_ne_one h1) hb).symm⟩

section Character

variable {A : Type*} [AddMonoid A] [TopologicalSpace A]

/-- A continuous additive character of `A`, as an element of the Pontryagin dual of
`Multiplicative A`. -/
def toPontryaginDual (χ : AddChar A Circle) (hχ : Continuous χ) :
    PontryaginDual (Multiplicative A) where
  toMonoidHom := toMonoidHomEquiv χ
  continuous_toFun := hχ.comp continuous_toAdd

/-- `toPontryaginDual` evaluates the character. -/
@[simp]
theorem toPontryaginDual_apply (χ : AddChar A Circle) (hχ : Continuous χ) (x : A) :
    χ.toPontryaginDual hχ (.ofAdd x) = χ x :=
  (rfl)

/-- An element of the Pontryagin dual of `Multiplicative A`, as an additive character of `A`. -/
def _root_.PontryaginDual.toAddChar (χ : PontryaginDual (Multiplicative A)) : AddChar A Circle :=
  toMonoidHomEquiv.symm χ.toMonoidHom

/-- `PontryaginDual.toAddChar` evaluates the character. -/
@[simp]
theorem _root_.PontryaginDual.toAddChar_apply (χ : PontryaginDual (Multiplicative A)) (x : A) :
    χ.toAddChar x = χ (.ofAdd x) :=
  (rfl)

/-- `PontryaginDual.toAddChar` gives continuous characters. -/
theorem _root_.PontryaginDual.continuous_toAddChar (χ : PontryaginDual (Multiplicative A)) :
    Continuous χ.toAddChar :=
  χ.continuous.comp continuous_ofAdd

/-- `toPontryaginDual` is a left inverse of `PontryaginDual.toAddChar`. -/
@[simp]
theorem toPontryaginDual_toAddChar (χ : PontryaginDual (Multiplicative A)) :
    χ.toAddChar.toPontryaginDual χ.continuous_toAddChar = χ :=
  PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, toPontryaginDual_apply, PontryaginDual.toAddChar_apply]

/-- `PontryaginDual.toAddChar` is a left inverse of `toPontryaginDual`. -/
@[simp]
theorem _root_.PontryaginDual.toAddChar_toPontryaginDual (χ : AddChar A Circle)
    (hχ : Continuous χ) : (χ.toPontryaginDual hχ).toAddChar = χ :=
  DFunLike.ext _ _ fun x ↦ by rw [PontryaginDual.toAddChar_apply, toPontryaginDual_apply]

/-- Distinct continuous characters give distinct elements of the dual. -/
theorem toPontryaginDual_injective {χ χ' : AddChar A Circle} (hχ : Continuous χ)
    (hχ' : Continuous χ') (h : χ.toPontryaginDual hχ = χ'.toPontryaginDual hχ') : χ = χ' := by
  rw [← PontryaginDual.toAddChar_toPontryaginDual χ hχ, h,
    PontryaginDual.toAddChar_toPontryaginDual]

/-- `toPontryaginDual` sends only the trivial character to the trivial element of the dual. -/
@[simp]
theorem toPontryaginDual_eq_one_iff {χ : AddChar A Circle} (hχ : Continuous χ) :
    χ.toPontryaginDual hχ = 1 ↔ χ = 1 := by
  refine ⟨fun h ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h ↦ PontryaginDual.ext fun x ↦ ?_⟩
  · rw [← toPontryaginDual_apply χ hχ, h, PontryaginDual.one_apply, one_apply]
  · rw [← ofAdd_toAdd x, toPontryaginDual_apply, h, one_apply, PontryaginDual.one_apply]

/-- `PontryaginDual.toAddChar` sends only the trivial element of the dual to the trivial
character. -/
@[simp]
theorem _root_.PontryaginDual.toAddChar_eq_one_iff {χ : PontryaginDual (Multiplicative A)} :
    χ.toAddChar = 1 ↔ χ = 1 := by
  rw [← toPontryaginDual_eq_one_iff χ.continuous_toAddChar, toPontryaginDual_toAddChar]

end Character

section Additive

variable {R V : Type*} [AddCommGroup R] [AddCommGroup V] [TopologicalSpace V]
  (ψ : AddChar R Circle) (B : V →+ V →+ R)

/-- **The pairing map of a biadditive pairing**: for a pairing `B : V × V → R`, additive in each
variable, and a character `ψ` of `R` such that `(x, y) ↦ ψ (B x y)` is continuous, the
homomorphism `y ↦ (x ↦ ψ (B x y))` from `V` to its Pontryagin dual. -/
def addPairingDual (hB : Continuous fun p : V × V ↦ ψ (B p.1 p.2)) :
    Multiplicative V →* PontryaginDual (Multiplicative V) where
  toFun y := (ψ.compAddMonoidHom (B.flip y.toAdd)).toPontryaginDual <| by
    simpa [Function.comp_def] using hB.comp (continuous_id.prodMk (continuous_const (y := y.toAdd)))
  map_one' := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, toPontryaginDual_apply, PontryaginDual.one_apply]
    simp
  map_mul' y y' := PontryaginDual.ext fun x ↦ by
    rw [← ofAdd_toAdd x, PontryaginDual.mul_apply, toPontryaginDual_apply,
      toPontryaginDual_apply, toPontryaginDual_apply]
    simp [AddChar.map_add_eq_mul]

@[simp]
theorem addPairingDual_apply_apply (hB : Continuous fun p : V × V ↦ ψ (B p.1 p.2)) (y x : V) :
    addPairingDual ψ B hB (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  (rfl)

variable {ψ B}

/-- `addPairingDual` is continuous for the compact-open topology on the Pontryagin dual. -/
theorem continuous_addPairingDual (hB : Continuous fun p : V × V ↦ ψ (B p.1 p.2)) :
    Continuous (addPairingDual ψ B hB) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry _
    (hB.comp ((continuous_toAdd.comp continuous_snd).prodMk (continuous_toAdd.comp continuous_fst)))

section OpenMapping

variable [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SigmaCompactSpace V]

/-- `Multiplicative V` is definitionally `V`, so it inherits σ-compactness. -/
local instance : SigmaCompactSpace (Multiplicative V) := ‹SigmaCompactSpace V›

variable (ψ B) in
/-- **Pontryagin self-duality through a biadditive pairing**: if `V` is locally compact and
σ-compact and `y ↦ (x ↦ ψ (B x y))` is bijective, it is an isomorphism of topological groups from
`V` onto its Pontryagin dual. -/
def addPairingContinuousMulEquiv (hB : Continuous fun p : V × V ↦ ψ (B p.1 p.2))
    (hbij : Bijective (addPairingDual ψ B hB)) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  let e := MulEquiv.ofBijective (addPairingDual ψ B hB) hbij
  { e with
    continuous_toFun := continuous_addPairingDual hB
    continuous_invFun := (Equiv.toHomeomorphOfContinuousOpen e.toEquiv
      (continuous_addPairingDual hB)
      ((addPairingDual ψ B hB).isOpenMap_of_sigmaCompact hbij.2
        (continuous_addPairingDual hB))).symm.continuous }

@[simp]
theorem addPairingContinuousMulEquiv_apply_apply (hB : Continuous fun p : V × V ↦ ψ (B p.1 p.2))
    (hbij : Bijective (addPairingDual ψ B hB)) (y x : V) :
    addPairingContinuousMulEquiv ψ B hB hbij (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  (rfl)

end OpenMapping

end Additive

section Ring

variable {R V : Type*} [CommRing R] [TopologicalSpace R] [AddCommGroup V] [Module R V]
  [TopologicalSpace V] (ψ : AddChar R Circle) (B : V →ₗ[R] V →ₗ[R] R)

/-- The continuous character `x ↦ ψ (B x y)` of `V`, as an element of the Pontryagin dual. -/
def pairingCharacter (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) (y : V) :
    PontryaginDual (Multiplicative V) :=
  addPairingDual ψ (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom) (hψ.comp hB) (.ofAdd y)

@[simp]
theorem pairingCharacter_apply (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (y x : V) : pairingCharacter ψ B hψ hB y (.ofAdd x) = ψ (B x y) :=
  (rfl)

/-- **The pairing map into the Pontryagin dual**: `y ↦ (x ↦ ψ (B x y))`, as a homomorphism from
`V` to its Pontryagin dual. This is `addPairingDual` for the bilinear pairing `B`. -/
def pairingDual (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) :
    Multiplicative V →* PontryaginDual (Multiplicative V) :=
  addPairingDual ψ (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom) (hψ.comp hB)

@[simp]
theorem pairingDual_apply_apply (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (y x : V) : pairingDual ψ B hψ hB (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  (rfl)

variable {ψ B}

/-- `pairingDual` is continuous for the compact-open topology on the Pontryagin dual. -/
theorem continuous_pairingDual (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) : Continuous (pairingDual ψ B hψ hB) :=
  continuous_addPairingDual (hψ.comp hB)

/-- **Injectivity of the pairing map** for a primitive character: if `ψ (a ·)` is nontrivial for
every `a ≠ 0` and `B x y = 0` for every `x` only when `y = 0`, then distinct `y` give distinct
characters `x ↦ ψ (B x y)`. -/
theorem pairingDual_injective_of_isPrimitive (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) (hprim : ψ.IsPrimitive)
    (hB' : Injective B.flip) : Injective (pairingDual ψ B hψ hB) := by
  refine (injective_iff_map_eq_one _).2 fun y hy ↦ ?_
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, B x y.toAdd ≠ 0 := by
    by_contra! h
    exact hne (toAdd_eq_zero.1 (hB' (LinearMap.ext fun x ↦ by simpa using h x)))
  refine hprim hx (DFunLike.ext _ _ fun t ↦ ?_)
  have := DFunLike.congr_fun hy (.ofAdd (t • x))
  rw [← ofAdd_toAdd y, pairingDual_apply_apply] at this
  simpa [mul_comm, mulShift_apply] using this

/-- **Surjectivity of the pairing map.** Suppose that every continuous character of `R` is
`t ↦ ψ (a t)` for some `a`, that `V` is a finite free `R`-module with continuous scalar
multiplication, and that `y ↦ B (·, y)` is surjective onto the dual module. Then every continuous
character of `V` is `x ↦ ψ (B x y)` for some `y`. -/
theorem pairingDual_surjective [ContinuousSMul R V] [Module.Free R V] [Module.Finite R V]
    (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (hF : ∀ χ : AddChar R Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Surjective B.flip) : Surjective (pairingDual ψ B hψ hB) := by
  intro χ
  let b := Module.Free.chooseBasis R V
  -- Each coordinate line carries the continuous character `t ↦ χ (t • bᵢ)` of `R`.
  have hline (i : Module.Free.ChooseBasisIndex R V) :
      ∃ a, ∀ t, χ (.ofAdd (t • b i)) = ψ (a * t) := by
    let χi : AddChar R Circle :=
      { toFun t := χ (.ofAdd (t • b i))
        map_zero_eq_one' := by simp
        map_add_eq_mul' s t := by rw [add_smul, ofAdd_add, map_mul] }
    obtain ⟨a, ha⟩ := hF χi (χ.continuous.comp (continuous_ofAdd.comp
      (continuous_id.smul continuous_const)))
    exact ⟨a, fun t ↦ by simpa [χi, mulShift_apply] using DFunLike.congr_fun ha t⟩
  choose a ha using hline
  -- The linear form with `ℓ (bᵢ) = aᵢ` is `B (·, y)` for some `y`.
  obtain ⟨y, hy⟩ := hB' (b.constr R a)
  refine ⟨.ofAdd y, PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [pairingDual_apply_apply, ← LinearMap.flip_apply, hy, Module.Basis.constr_apply_fintype,
    map_sum_eq_prod]
  conv_rhs => rw [← b.sum_repr v, ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [ha, Module.Basis.equivFun_apply, smul_eq_mul, mul_comm]

/-- **The pairing map is bijective** for a primitive `ψ` such that every continuous character of
`R` is `ψ (a ·)` for some `a`, a finite free `R`-module `V` and a pairing `B` for which
`y ↦ B (·, y)` is a bijection onto the dual module. -/
theorem pairingDual_bijective_of_isPrimitive [ContinuousSMul R V] [Module.Free R V]
    [Module.Finite R V] (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (hprim : ψ.IsPrimitive) (hF : ∀ χ : AddChar R Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Bijective B.flip) : Bijective (pairingDual ψ B hψ hB) :=
  ⟨pairingDual_injective_of_isPrimitive hψ hB hprim hB'.1, pairingDual_surjective hψ hB hF hB'.2⟩

section OpenMapping

variable [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SigmaCompactSpace V]

variable (ψ B) in
/-- **Pontryagin self-duality through a bilinear pairing**: if `V` is locally compact and
σ-compact and `y ↦ (x ↦ ψ (B x y))` is bijective, it is an isomorphism of topological groups from
`V` onto its Pontryagin dual. -/
def pairingContinuousMulEquivOfBijective (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) (hbij : Bijective (pairingDual ψ B hψ hB)) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  addPairingContinuousMulEquiv ψ _ (hψ.comp hB) hbij

@[simp]
theorem pairingContinuousMulEquivOfBijective_apply_apply (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) (hbij : Bijective (pairingDual ψ B hψ hB))
    (y x : V) :
    pairingContinuousMulEquivOfBijective ψ B hψ hB hbij (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  (rfl)

end OpenMapping

end Ring

variable {F V : Type*} [Field F] [TopologicalSpace F] [AddCommGroup V] [Module F V]
  [TopologicalSpace V] {ψ : AddChar F Circle} {B : V →ₗ[F] V →ₗ[F] F}

/-- **Injectivity of the pairing map.** If `ψ` is nontrivial and `B x y = 0` for every `x` only
when `y = 0`, then distinct `y` give distinct characters `x ↦ ψ (B x y)`. -/
theorem pairingDual_injective (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (h1 : ψ ≠ 1) (hB' : Injective B.flip) : Injective (pairingDual ψ B hψ hB) :=
  pairingDual_injective_of_isPrimitive hψ hB (IsPrimitive.of_ne_one h1) hB'

/-- **The pairing map is bijective** for a nontrivial `ψ` such that every continuous character
of `F` is `ψ (a ·)` for some `a`, a finite-dimensional `V` and a pairing `B` for which
`y ↦ B (·, y)` is injective. -/
theorem pairingDual_bijective [ContinuousSMul F V] [FiniteDimensional F V]
    (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Injective B.flip) : Bijective (pairingDual ψ B hψ hB) :=
  ⟨pairingDual_injective hψ hB h1 hB', pairingDual_surjective hψ hB hF
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hB')⟩

section OpenMapping

variable [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SigmaCompactSpace V]
  [ContinuousSMul F V] [FiniteDimensional F V]

/-- `Multiplicative V` is definitionally `V`, so it inherits σ-compactness. -/
local instance : SigmaCompactSpace (Multiplicative V) := ‹SigmaCompactSpace V›

/-- **The pairing map is open** when `V` is locally compact and σ-compact, under the hypotheses
of `pairingDual_surjective`. -/
theorem isOpenMap_pairingDual (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Surjective B.flip) : IsOpenMap (pairingDual ψ B hψ hB) :=
  (pairingDual ψ B hψ hB).isOpenMap_of_sigmaCompact (pairingDual_surjective hψ hB hF hB')
    (continuous_pairingDual hψ hB)

variable (ψ B) in
/-- **Pontryagin self-duality of `V`**: under the hypotheses of `pairingDual_bijective`, for `V`
locally compact and σ-compact, `y ↦ (x ↦ ψ (B x y))` is an isomorphism of topological groups from
`V` onto its Pontryagin dual. -/
def pairingContinuousMulEquiv (hψ : Continuous ψ) (hB : Continuous fun p : V × V ↦ B p.1 p.2)
    (h1 : ψ ≠ 1) (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Injective B.flip) : Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  pairingContinuousMulEquivOfBijective ψ B hψ hB (pairingDual_bijective hψ hB h1 hF hB')

@[simp]
theorem pairingContinuousMulEquiv_apply_apply (hψ : Continuous ψ)
    (hB : Continuous fun p : V × V ↦ B p.1 p.2) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Injective B.flip) (y x : V) :
    pairingContinuousMulEquiv ψ B hψ hB h1 hF hB' (.ofAdd y) (.ofAdd x) = ψ (B x y) :=
  pairingContinuousMulEquivOfBijective_apply_apply ..

end OpenMapping

section ModuleTopology

variable [IsTopologicalRing F] [LocallyCompactSpace F] [SigmaCompactSpace F] [IsModuleTopology F V]
  [FiniteDimensional F V]

variable (ψ B) in
/-- **Pontryagin self-duality of a vector space with its module topology.** For a locally compact
σ-compact field `F`, a nontrivial continuous character `ψ` of `F` such that every continuous
character of `F` is `ψ (a ·)` for some `a`, a finite-dimensional `F`-vector space `V` with its
module topology and a bilinear pairing `B` for which `y ↦ B (·, y)` is injective,
`y ↦ (x ↦ ψ (B x y))` is an isomorphism of topological groups from `V` onto its Pontryagin
dual. -/
def pairingContinuousMulEquivOfModuleTopology (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Injective B.flip) : Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : LocallyCompactSpace V := TauCeti.ModuleTopology.locallyCompactSpace (Module.finBasis F V)
  have : SigmaCompactSpace V := TauCeti.ModuleTopology.sigmaCompactSpace (Module.finBasis F V)
  pairingContinuousMulEquiv ψ B hψ (IsModuleTopology.continuous_bilinear_of_finite_left B) h1 hF
    hB'

@[simp]
theorem pairingContinuousMulEquivOfModuleTopology_apply_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hF : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (hB' : Injective B.flip) (y x : V) :
    pairingContinuousMulEquivOfModuleTopology ψ B hψ h1 hF hB' (.ofAdd y) (.ofAdd x) =
      ψ (B x y) :=
  (rfl)

end ModuleTopology

end AddChar
