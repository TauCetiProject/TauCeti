/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Rank-one twists

For a one-dimensional representation `V`, a linear equivalence `e : V ≃ k` identifies
`V⁺ ⊗ P` with `Hom(V, P)`. This file packages the elementary equivariance calculation used
when an isomorphism `P ≃ H` is equivariant up to the character of `V`.

It also identifies the conjugation representation `Hom(V, P)` with `P` twisted by the inverse of
the character `κ` of `V`: evaluation at the vector `v = e.symm 1` is an equivalence of
representations `Hom(V, P) ≃ P(κ⁻¹)`, since `g` sends `f` to `σ g ∘ f ∘ ρ g⁻¹` and `ρ g⁻¹ v` is
`κ(g)⁻¹ v`. When `V` is the Tate module of a Lubin–Tate formal group and `κ` its Galois
character, `Hom(V, P)` is the inverse Tate twist of `P`, which turns a module of local units on
which a tame group acts through `κ` into one on which it acts trivially. The character does not
depend on the coordinate (`Representation.rankOneCharacter_eq_rankOneCharacter`), and replacing
`v` by `b • v` multiplies the evaluation by `b`. Postcomposition with an intertwining map
corresponds to applying that map after evaluation, and the invariants of `Hom(V, P)` are the maps
sending `v` into the `κ`-eigenvectors of `P`.

## Main definitions

* `LinearEquiv.rankOneHomEquiv`: the coordinate isomorphism `P ≃ Hom(V, P)`.
* `Representation.rankOneTwistEquiv`: an isomorphism `H ≃ V⁺ ⊗ P` from an isomorphism
  `P ≃ H` equivariant up to the character of `V`.
* `Representation.linHomEquivCharTwist`: evaluation at `e.symm 1`, the equivalence
  `Hom(V, P) ≃ P(κ⁻¹)`.
* `Representation.linHomQuotientEquiv`: imposing `g = 1` on `Hom(V, P)` amounts to imposing
  `g = κ(g)` on `P` before taking Hom, for any single element `g`.

## Main results

* `Representation.rankOneCharacter_eq_rankOneCharacter`: the character of a rank-one
  representation does not depend on the coordinate.
* `Representation.linHom_apply_apply_symm_one`: `(g • f)(v) = κ(g⁻¹) • σ g (f v)`.
* `Representation.linHomEquivCharTwist_apply_eq_smul`: changing the coordinate multiplies the
  evaluation by the coordinate of the new vector.
* `Representation.linHomEquivCharTwist_comp_compRight`: evaluation is natural in `P`.
* `Representation.mem_linHom_invariants_iff_rankOneCharacter_smul`: an invariant of `Hom(V, P)`
  is a map sending `v` to a `κ`-eigenvector.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2, p. 948, for the
  inverse Tate twist `M* = Hom(T, M)`.
-/

public section

open scoped TensorProduct

noncomputable section

universe u v w x

variable {k : Type u} {G : Type v}

section CommSemiring

variable [CommSemiring k]
  {V : Type w} [AddCommMonoid V] [Module k V]
  {P : Type x} [AddCommMonoid P] [Module k P]

namespace LinearEquiv

-- Adapted from the Tau Ceti lookahead branch
-- `lookahead/ClassFieldTheory/kummer-equiv-mixed-equivariant` (split 1).
/-- A choice of coordinate on a rank-one module identifies a vector with the linear map obtained
by multiplying that coordinate by the vector. -/
def rankOneHomEquiv (e : V ≃ₗ[k] k) : P ≃ₗ[k] V →ₗ[k] P :=
  (LinearMap.ringLmapEquivSelf k k P).symm.trans
    (e.symm.arrowCongr (LinearEquiv.refl k P))

/-- Evaluation of the coordinate identification `P ≃ Hom(V, P)`. -/
@[simp]
theorem rankOneHomEquiv_apply_apply (e : V ≃ₗ[k] k) (x : P) (v : V) :
    e.rankOneHomEquiv x v = e v • x :=
  by simp [rankOneHomEquiv]

/-- The inverse coordinate identification evaluates a linear map on the vector with coordinate
`1`. -/
@[simp]
theorem rankOneHomEquiv_symm_apply (e : V ≃ₗ[k] k) (f : V →ₗ[k] P) :
    e.rankOneHomEquiv.symm f = f (e.symm 1) :=
  by simp [rankOneHomEquiv]

/-- Two linear maps out of a rank-one module agree exactly when they agree on the vector with
coordinate `1`. -/
theorem linearMap_ext_iff (e : V ≃ₗ[k] k) {f f' : V →ₗ[k] P} :
    f = f' ↔ f (e.symm 1) = f' (e.symm 1) := by
  rw [← e.rankOneHomEquiv_symm_apply, ← e.rankOneHomEquiv_symm_apply,
    e.rankOneHomEquiv.symm.injective.eq_iff]

end LinearEquiv

namespace Representation

section Monoid

variable [Monoid G]

-- Adapted from the Tau Ceti lookahead branch
-- `lookahead/ClassFieldTheory/kummer-equiv-mixed-equivariant` (split 1).
/-- The character through which a monoid acts on a representation with a chosen rank-one
coordinate: `g` acts by the coordinate of the image of the vector with coordinate `1`. -/
def rankOneCharacter (rho : Representation k G V) (e : V ≃ₗ[k] k) : G →* k where
  toFun g := e (rho g (e.symm 1))
  map_one' := by simp
  map_mul' g h := by
    have hv : rho h (e.symm 1) = e (rho h (e.symm 1)) • e.symm 1 := e.injective (by simp)
    rw [map_mul, mul_apply_eq_comp]
    nth_rw 1 [hv]
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]

/-- The value of the rank-one character at `g` is the coordinate of `g` applied to the vector
with coordinate `1`. -/
@[simp]
theorem rankOneCharacter_apply (rho : Representation k G V) (e : V ≃ₗ[k] k) (g : G) :
    rankOneCharacter rho e g = e (rho g (e.symm 1)) := by
  unfold rankOneCharacter
  rfl

/-- A representation on a module with a coordinate `V ≃ k` acts through its rank-one
character. -/
theorem rankOneCharacter_smul (rho : Representation k G V) (e : V ≃ₗ[k] k)
    (g : G) (v : V) :
    rho g v = rankOneCharacter rho e g • v := by
  have hv : v = e v • e.symm 1 := by
    apply e.injective
    simp
  rw [hv, map_smul, rankOneCharacter_apply]
  apply e.injective
  simp [mul_comm]

/-- **The rank-one character does not depend on the coordinate.** -/
theorem rankOneCharacter_eq_rankOneCharacter (rho : Representation k G V) (e e' : V ≃ₗ[k] k) :
    rankOneCharacter rho e = rankOneCharacter rho e' := by
  ext g
  rw [rankOneCharacter_apply, rankOneCharacter_smul rho e' g]
  simp

end Monoid

section Group

variable [Group G]

/-- The rank-one character of a group representation takes unit values. -/
theorem isUnit_rankOneCharacter (rho : Representation k G V) (e : V ≃ₗ[k] k) (g : G) :
    IsUnit (rankOneCharacter rho e g) :=
  (Group.isUnit g).map (rankOneCharacter rho e)

/-- The rank-one character of a representation is nonzero. -/
theorem rankOneCharacter_ne_zero [Nontrivial k]
    (rho : Representation k G V) (e : V ≃ₗ[k] k)
    (g : G) :
    rankOneCharacter rho e g ≠ 0 :=
  (isUnit_rankOneCharacter rho e g).ne_zero

/-- The inverse of the unit `κ(g)` is `κ(g⁻¹)`. -/
@[simp]
theorem val_inv_toHomUnits_rankOneCharacter (rho : Representation k G V) (e : V ≃ₗ[k] k)
    (g : G) :
    ((((rankOneCharacter rho e).toHomUnits g)⁻¹ : kˣ) : k) = rankOneCharacter rho e g⁻¹ := by
  rw [← map_inv, MonoidHom.coe_toHomUnits]

/-- Since `κ(g⁻¹)` acts as the inverse of `κ(g)`, the equation `κ(g⁻¹) • x = y` is equivalent to
`x = κ(g) • y`. -/
theorem rankOneCharacter_inv_smul_eq_iff (rho : Representation k G V) (e : V ≃ₗ[k] k) (g : G)
    {x y : P} :
    rankOneCharacter rho e g⁻¹ • x = y ↔ x = rankOneCharacter rho e g • y := by
  simpa [Units.smul_def] using
    inv_smul_eq_iff (g := (rankOneCharacter rho e).toHomUnits g) (a := x) (b := y)

variable {H : Type*} [AddCommMonoid H] [Module k H]

-- Adapted from the Tau Ceti lookahead branch
-- `lookahead/ClassFieldTheory/kummer-equiv-mixed-equivariant` (split 1).
/-- **Removal of a rank-one twist.** If `Psi : P ≃ H` satisfies
`chi(g) · g(Psi x) = Psi(gx)` for the character of the rank-one representation `rho`, then
`H` is equivariantly isomorphic to `rho⁺ ⊗ P`. -/
def rankOneTwistEquiv (rho : Representation k G V) (sigma : Representation k G P)
    (tau : Representation k G H) (e : V ≃ₗ[k] k) (Psi : P ≃ₗ[k] H)
    (hPsi : ∀ (g : G) (x : P),
      rankOneCharacter rho e g • tau g (Psi x) = Psi (sigma g x)) :
    tau.Equiv (rho.dual.tprod sigma) :=
  haveI : Module.Finite k V := Module.Finite.equiv e.symm
  haveI : Module.Projective k V := Module.Projective.of_equiv' e.symm
  (Representation.Equiv.mk (Psi.symm.trans e.rankOneHomEquiv) fun g ↦ by
    ext y v
    have htwist : rankOneCharacter rho e g • Psi.symm (tau g y) = sigma g (Psi.symm y) := by
      rw [← map_smul, ← Psi.symm_apply_apply (sigma g _), ← hPsi, Psi.apply_symm_apply]
    have hinv : e (rho g⁻¹ v) = rankOneCharacter rho e g⁻¹ * e v := by
      rw [rankOneCharacter_smul rho e g⁻¹ v, map_smul, smul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      Representation.linHom_apply, LinearEquiv.rankOneHomEquiv_apply_apply, hinv, map_smul,
      ← htwist, smul_smul]
    rw [mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]).trans
    (Representation.Equiv.dualTensorHomOfProjective rho sigma).symm

/-- After contraction, the twist-removal equivalence sends `y` to the coordinate map of
`Psi⁻¹ y`. -/
@[simp]
theorem dualTensorHom_rankOneTwistEquiv (rho : Representation k G V)
    (sigma : Representation k G P) (tau : Representation k G H) (e : V ≃ₗ[k] k)
    (Psi : P ≃ₗ[k] H)
    (hPsi : ∀ (g : G) (x : P),
      rankOneCharacter rho e g • tau g (Psi x) = Psi (sigma g x)) (y : H) :
    dualTensorHom k V P (rankOneTwistEquiv rho sigma tau e Psi hPsi y) =
      e.rankOneHomEquiv (Psi.symm y) := by
  have : Module.Finite k V := Module.Finite.equiv e.symm
  have : Module.Projective k V := Module.Projective.of_equiv' e.symm
  rw [← Representation.Equiv.dualTensorHomOfProjective_apply rho sigma, rankOneTwistEquiv,
    Representation.Equiv.trans_apply, Representation.Equiv.apply_symm_apply,
    Representation.Equiv.mk_apply, LinearEquiv.trans_apply]

/-- The inverse of the twist-removal equivalence evaluates the contracted tensor on the vector
with coordinate `1` and applies `Psi`. -/
@[simp]
theorem rankOneTwistEquiv_symm_apply (rho : Representation k G V)
    (sigma : Representation k G P) (tau : Representation k G H) (e : V ≃ₗ[k] k)
    (Psi : P ≃ₗ[k] H)
    (hPsi : ∀ (g : G) (x : P),
      rankOneCharacter rho e g • tau g (Psi x) = Psi (sigma g x))
    (t : Module.Dual k V ⊗[k] P) :
    (rankOneTwistEquiv rho sigma tau e Psi hPsi).symm t =
      Psi (dualTensorHom k V P t (e.symm 1)) := by
  obtain ⟨y, rfl⟩ := (rankOneTwistEquiv rho sigma tau e Psi hPsi).surjective t
  simp

/-- Evaluated on the vector `v` with coordinate `1`, the conjugate `g • f = σ g ∘ f ∘ ρ g⁻¹` of
a linear map `f : V → P` is `κ(g⁻¹) • σ g (f v)`, where `κ` is the rank-one character of `V`. -/
theorem linHom_apply_apply_symm_one (rho : Representation k G V) (sigma : Representation k G P)
    (e : V ≃ₗ[k] k) (g : G) (f : V →ₗ[k] P) :
    linHom rho sigma g f (e.symm 1) = rankOneCharacter rho e g⁻¹ • sigma g (f (e.symm 1)) := by
  simp only [linHom_apply, LinearMap.comp_apply, rankOneCharacter_smul rho e g⁻¹, map_smul]

/-- **Evaluation at a basis vector untwists `Hom(V, P)`.** For a rank-one representation `V` of
character `κ` and a coordinate `e : V ≃ k`, evaluation at the vector `e.symm 1` is an equivalence
between the conjugation representation `Hom(V, P)` and `P` twisted by `κ⁻¹`. Its inverse sends
`x` to the linear map taking `e.symm 1` to `x`. -/
def linHomEquivCharTwist (rho : Representation k G V) (sigma : Representation k G P)
    (e : V ≃ₗ[k] k) :
    (linHom rho sigma).Equiv (charTwist (rankOneCharacter rho e).toHomUnits⁻¹ sigma) :=
  .mk e.rankOneHomEquiv.symm fun g ↦ by
    ext f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.rankOneHomEquiv_symm_apply, linHom_apply_apply_symm_one, charTwist_apply_apply,
      MonoidHom.inv_apply, val_inv_toHomUnits_rankOneCharacter]

/-- Evaluation at the vector with coordinate `1`. -/
@[simp]
theorem linHomEquivCharTwist_apply (rho : Representation k G V) (sigma : Representation k G P)
    (e : V ≃ₗ[k] k) (f : V →ₗ[k] P) :
    linHomEquivCharTwist rho sigma e f = f (e.symm 1) :=
  e.rankOneHomEquiv_symm_apply f

/-- The inverse of evaluation sends `x` to the linear map `v ↦ e v • x`. -/
@[simp]
theorem linHomEquivCharTwist_symm_apply_apply (rho : Representation k G V)
    (sigma : Representation k G P) (e : V ≃ₗ[k] k) (x : P) (v : V) :
    (linHomEquivCharTwist rho sigma e).symm x v = e v • x :=
  e.rankOneHomEquiv_apply_apply x v

/-- **Changing the basis vector.** If the vector with coordinate `1` for `e'` is `b • v`, where
`v` is the vector with coordinate `1` for `e` and `b = e (e'.symm 1)`, then evaluation for `e'` is
`b` times evaluation for `e`. -/
theorem linHomEquivCharTwist_apply_eq_smul (rho : Representation k G V)
    (sigma : Representation k G P) (e e' : V ≃ₗ[k] k) (f : V →ₗ[k] P) :
    linHomEquivCharTwist rho sigma e' f = e (e'.symm 1) • linHomEquivCharTwist rho sigma e f := by
  rw [linHomEquivCharTwist_apply, linHomEquivCharTwist_apply, ← map_smul]
  congr 1
  exact e.injective (by simp)

variable {Q : Type*} [AddCommMonoid Q] [Module k Q]

/-- **Evaluation is natural.** Postcomposing with an intertwining map `u : P → Q` and then
evaluating is evaluating and then applying `u`, as a map to the twist of `Q`. -/
theorem linHomEquivCharTwist_comp_compRight (rho : Representation k G V)
    {sigma : Representation k G P} {tau : Representation k G Q} (e : V ≃ₗ[k] k)
    (u : IntertwiningMap sigma tau) :
    (linHomEquivCharTwist rho tau e).toIntertwiningMap.comp (u.compRight rho) =
      (IntertwiningMap.charTwistLinearEquiv (rankOneCharacter rho e).toHomUnits⁻¹ u).comp
        (linHomEquivCharTwist rho sigma e).toIntertwiningMap := by
  ext f
  simp

end Group

end Representation

end CommSemiring

section CommRing

variable [CommRing k] [Group G] {V : Type w} [AddCommGroup V] [Module k V]
  {P : Type x} [AddCommGroup P] [Module k P]

namespace Representation

/-- **Invariants of `Hom(V, P)`.** A linear map `f : V → P` is invariant under conjugation
exactly when it sends the vector `v` with coordinate `1` to a vector on which `G` acts through the
character `κ` of `V`. -/
theorem mem_linHom_invariants_iff_rankOneCharacter_smul (rho : Representation k G V)
    (sigma : Representation k G P) (e : V ≃ₗ[k] k) (f : V →ₗ[k] P) :
    f ∈ (linHom rho sigma).invariants ↔
      ∀ g, sigma g (f (e.symm 1)) = rankOneCharacter rho e g • f (e.symm 1) := by
  simp only [mem_invariants, e.linearMap_ext_iff, linHom_apply_apply_symm_one,
    rankOneCharacter_inv_smul_eq_iff]

end Representation

end CommRing

namespace Representation

section

variable {R G V M : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid V] [Module R V] [AddCommGroup M] [Module R M]
  (ρ : Representation R G V) (σ : Representation R G M) (e : V ≃ₗ[R] R) (g : G)

/-- Evaluation at a basis vector takes the range of the conjugation difference onto
the range of the character-weighted difference. -/
theorem map_range_linHom_sub_one :
    (LinearMap.range (linHom ρ σ g - 1)).map e.rankOneHomEquiv.symm.toLinearMap =
      LinearMap.range (σ g - rankOneCharacter ρ e g • 1) := by
  have h : (linHomEquivCharTwist ρ σ e).toLinearEquiv.toLinearMap =
      (e.rankOneHomEquiv.symm : (V →ₗ[R] M) ≃ₗ[R] M).toLinearMap := by
    ext f
    simp
  rw [← h]
  simpa only [range_charTwist_sub_one, MonoidHom.inv_apply, inv_inv,
    MonoidHom.coe_toHomUnits] using (linHomEquivCharTwist ρ σ e).map_range_sub_one g

end

variable {R G V M : Type*} [CommRing R] [Group G]
  [AddCommMonoid V] [Module R V] [AddCommGroup M] [Module R M]
  (ρ : Representation R G V) (σ : Representation R G M) (e : V ≃ₗ[R] R) (g : G)

/-- For any `g`, postcomposition with the quotient map identifies `Hom(V, M)` modulo
`g = 1` with `Hom(V, M ⧸ range (σ g - κ(g) • 1))`, where `κ` is the character of `V`. -/
def linHomQuotientEquiv :
    ((V →ₗ[R] M) ⧸ LinearMap.range (linHom ρ σ g - 1)) ≃ₗ[R]
      (V →ₗ[R] M ⧸ LinearMap.range (σ g - rankOneCharacter ρ e g • 1)) :=
  (Submodule.Quotient.equiv _ _ e.rankOneHomEquiv.symm
    (map_range_linHom_sub_one ρ σ e g)).trans e.rankOneHomEquiv

/-- On representatives the comparison is postcomposition with the quotient map. -/
@[simp]
theorem linHomQuotientEquiv_apply_mk (f : V →ₗ[R] M) :
    linHomQuotientEquiv ρ σ e g (Submodule.Quotient.mk f) =
      (LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f := by
  rw [e.linearMap_ext_iff]
  simp [linHomQuotientEquiv]

/-- The inverse sends `mkQ ∘ f` to the class of `f`. -/
@[simp]
theorem linHomQuotientEquiv_symm_apply_comp (f : V →ₗ[R] M) :
    (linHomQuotientEquiv ρ σ e g).symm
      ((LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f) =
        Submodule.Quotient.mk f := by
  rw [← linHomQuotientEquiv_apply_mk, LinearEquiv.symm_apply_apply]

end Representation
