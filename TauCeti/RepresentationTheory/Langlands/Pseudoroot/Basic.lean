/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CocycleTwist
import Mathlib.Algebra.CharP.Reduced

/-!
# Local pseudoroots

The unnormalized Satake transform of an unramified group identifies its spherical Hecke algebra
with the invariants of the relative Weyl group `W₀` for an action on `k[Λ]`, `Λ` the cocharacter
lattice, which is twisted by a cocycle. On the points `Λ →* kˣ` of the dual torus the twisted
action is `w ∗ t = c w * w t`, where `c w = ((w Σ - Σ) / 2)(q)` for the sum `Σ` of the positive
roots. A **pseudoroot** is a point `a` of the dual torus with `a ^ 2 = Σ(q)⁻¹` that is fixed by the
twisted action. Translation by `a` turns the twisted action into the ordinary one. So the choice of
a pseudoroot turns a character of the spherical Hecke algebra, which is a twisted orbit of points,
into an ordinary orbit, the Satake parameter. A square root of `q` gives a pseudoroot, but a
pseudoroot can exist without one.

This file has the part of the theory that does not use the root datum: `Γ` is any group acting on
a monoid `X`, the twisted action is the affine action of a crossed cocycle `c` with values in the
characters `X →* kˣ`, and `s` is any character. The cocycle of a root datum and its pseudoroots
are in `TauCeti.RepresentationTheory.Langlands.Pseudoroot.RootDatum`.

## Main definitions

* `TauCeti.IsPseudoroot`: the predicate.
* `TauCeti.IsPseudoroot.orbitsEquiv`: translation by a pseudoroot, from ordinary to twisted
  orbits.
* `TauCeti.IsPseudoroot.invariantsEquiv`: the isomorphism from the twisted to the ordinary
  invariants of `k[X]`.
* `TauCeti.IsPseudoroot.parameterEquiv`: the parameter of a character of the algebra of twisted
  invariants, for a finite group and an algebraically closed field.
* `TauCeti.CrossedCocycle.compDual`: restriction of a cocycle of characters.

## Main results

* `TauCeti.IsPseudoroot.mul_iff`: the pseudoroots are a torsor under the invariant characters of
  order dividing two.
* `TauCeti.IsPseudoroot.eq_of_charTwo`: uniqueness in characteristic two.
* `TauCeti.IsPseudoroot.compDual`: pseudoroots restrict.

## References

* D. Treumann and A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*,
  Ann. of Math. 183 (2016), §7.4. Their pseudoroot is the inverse of the one used here, and their
  twist is the inverse of `c`.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti

variable {Γ X k : Type*} [Group Γ]

section Defs

variable [Monoid X] [CommMonoid k] {α : Γ →* MulAut X}

/-- A **pseudoroot** for a cocycle `c` of characters of `X` and a character `s`: a character `a`
with `a ^ 2 = s⁻¹` which is fixed by the action `θ ↦ c γ * γ θ` twisted by `c`. -/
structure IsPseudoroot (c : CrossedCocycle (α.dualAction kˣ)) (s a : X →* kˣ) : Prop where
  /-- The square of a pseudoroot is `s⁻¹`. -/
  sq_eq : a ^ 2 = s⁻¹
  /-- A pseudoroot is fixed by the twisted action. -/
  affineAction_eq (γ : Γ) : c.affineAction γ a = a

variable {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ}

namespace IsPseudoroot

/-- A pseudoroot trivializes the cocycle. -/
theorem eq_smul_one (h : IsPseudoroot c s a) : c = a • (1 : CrossedCocycle (α.dualAction kˣ)) :=
  CrossedCocycle.eq_smul_one_iff_affineAction.mpr h.affineAction_eq

/-- If a pseudoroot exists, then the square of the cocycle is the coboundary of `s`. -/
theorem sq_apply (h : IsPseudoroot c s a) (γ : Γ) : c γ ^ 2 = α.dualAction kˣ γ s / s := by
  have hs : s = (a ^ 2)⁻¹ := by rw [h.sq_eq, inv_inv]
  rw [h.eq_smul_one, hs, CrossedCocycle.smul_apply, CrossedCocycle.one_apply, map_inv, map_pow,
    mul_one, div_inv_eq_mul, ← div_eq_mul_inv, div_pow, div_eq_inv_mul]

/-- **The pseudoroots are a torsor**: if `a` is a pseudoroot, then `a * z` is one exactly when `z`
is an invariant character with `z ^ 2 = 1`. -/
theorem mul_iff (h : IsPseudoroot c s a) {z : X →* kˣ} :
    IsPseudoroot c s (a * z) ↔ z ^ 2 = 1 ∧ ∀ γ, α.dualAction kˣ γ z = z := by
  have hz (γ : Γ) : c.affineAction γ (a * z) = a * z ↔ α.dualAction kˣ γ z = z := by
    rw [h.eq_smul_one, CrossedCocycle.affineAction_smul_mul, mul_right_inj,
      CrossedCocycle.affineAction_one_apply]
  have hsq : (a * z) ^ 2 = s⁻¹ ↔ z ^ 2 = 1 := by rw [mul_pow, h.sq_eq, mul_eq_left]
  exact ⟨fun h' ↦ ⟨hsq.mp h'.sq_eq, fun γ ↦ (hz γ).mp (h'.affineAction_eq γ)⟩,
    fun h' ↦ ⟨hsq.mpr h'.1, fun γ ↦ (hz γ).mpr (h'.2 γ)⟩⟩

/-- **Translation by a pseudoroot takes the ordinary orbits to the twisted orbits.** -/
def orbitsEquiv (h : IsPseudoroot c s a) :
    (1 : CrossedCocycle (α.dualAction kˣ)).AffineOrbits ≃ c.AffineOrbits :=
  (CrossedCocycle.affineOrbitsSMulEquiv a 1).trans
    (CrossedCocycle.affineOrbitsCongr h.eq_smul_one.symm)

@[simp]
theorem orbitsEquiv_mk (h : IsPseudoroot c s a) (θ : X →* kˣ) :
    h.orbitsEquiv (Quotient.mk'' θ) = Quotient.mk'' (a * θ) := by
  simp [orbitsEquiv]

/-- Division by a pseudoroot takes the twisted orbits to the ordinary orbits. -/
@[simp]
theorem orbitsEquiv_symm_mk (h : IsPseudoroot c s a) (θ : X →* kˣ) :
    h.orbitsEquiv.symm (Quotient.mk'' θ) = Quotient.mk'' (a⁻¹ * θ) := by
  rw [Equiv.symm_apply_eq, orbitsEquiv_mk, mul_inv_cancel_left]

end IsPseudoroot

variable (c) in
/-- **Restriction of a cocycle of characters.** Let `Δ` act on `Y`, and let `g : Δ → Γ` and
`f : Y → X` be compatible homomorphisms. A cocycle `c` of characters of `X` restricts to the
cocycle `δ ↦ c (g δ) ∘ f` of characters of `Y`. -/
def CrossedCocycle.compDual {Δ Y : Type*} [Group Δ] [Monoid Y] {β : Δ →* MulAut Y} (g : Δ →* Γ)
    (f : Y →* X) (hf : ∀ δ y, f (β δ y) = α (g δ) (f y)) : CrossedCocycle (β.dualAction kˣ) :=
  (c.comap g).map (MonoidHom.compHom' f) fun δ θ ↦ by
    ext y
    obtain ⟨y, rfl⟩ := (β δ).surjective y
    simp [hf]

@[simp]
theorem CrossedCocycle.compDual_apply {Δ Y : Type*} [Group Δ] [Monoid Y] {β : Δ →* MulAut Y}
    (g : Δ →* Γ) (f : Y →* X) (hf : ∀ δ y, f (β δ y) = α (g δ) (f y)) (δ : Δ) :
    c.compDual g f hf δ = (c (g δ)).comp f := by
  ext y
  simp [CrossedCocycle.compDual]

/-- The restriction of a pseudoroot is a pseudoroot. -/
theorem IsPseudoroot.compDual (h : IsPseudoroot c s a) {Δ Y : Type*} [Group Δ] [Monoid Y]
    {β : Δ →* MulAut Y} (g : Δ →* Γ) (f : Y →* X) (hf : ∀ δ y, f (β δ y) = α (g δ) (f y)) :
    IsPseudoroot (c.compDual g f hf) (s.comp f) (a.comp f) where
  sq_eq := by
    rw [← MonoidHom.inv_comp, ← h.sq_eq]
    ext y
    simp
  affineAction_eq δ := by
    ext y
    obtain ⟨y, rfl⟩ := (β δ).surjective y
    simpa [hf] using congr(($(h.affineAction_eq (g δ)) (f (β δ y)) : k))

end Defs

/-- **In characteristic two a pseudoroot is unique**, because squaring is injective. -/
theorem IsPseudoroot.eq_of_charTwo [Monoid X] [CommRing k] [IsReduced k] [CharP k 2]
    {α : Γ →* MulAut X} {c : CrossedCocycle (α.dualAction kˣ)} {s a a' : X →* kˣ}
    (h : IsPseudoroot c s a) (h' : IsPseudoroot c s a') : a = a' := by
  ext x
  refine frobenius_inj k 2 ?_
  simpa [frobenius_def] using congr(($(h.sq_eq.trans h'.sq_eq.symm) x : k))

namespace IsPseudoroot

section Invariants

variable [Monoid X] [CommSemiring k] {α : Γ →* MulAut X}
  {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ}

/-- The twist by a pseudoroot is an ordinary invariant exactly when the function is a twisted
invariant. For the Satake transform it is the multiplication by the square root of the modulus
character, which makes the unnormalized transform invariant. -/
theorem charTwist_mem_invariants_iff (h : IsPseudoroot c s a) {f : MonoidAlgebra k X} :
    MonoidAlgebra.charTwist a f ∈
        (1 : CrossedCocycle (α.dualAction kˣ)).monoidAlgebraInvariants ↔
      f ∈ c.monoidAlgebraInvariants := by
  rw [CrossedCocycle.charTwist_mem_monoidAlgebraInvariants_iff, ← h.eq_smul_one]

/-- **The twist by a pseudoroot identifies the twisted invariants with the ordinary
invariants.** -/
noncomputable def invariantsEquiv (h : IsPseudoroot c s a) :
    c.monoidAlgebraInvariants ≃ₐ[k]
      (1 : CrossedCocycle (α.dualAction kˣ)).monoidAlgebraInvariants :=
  (Subalgebra.equivOfEq _ _ (congrArg _ h.eq_smul_one)).trans
    (CrossedCocycle.monoidAlgebraInvariantsSMulEquiv 1 a)

@[simp]
theorem coe_invariantsEquiv (h : IsPseudoroot c s a) (f : c.monoidAlgebraInvariants) :
    (h.invariantsEquiv f : MonoidAlgebra k X) =
      MonoidAlgebra.charTwist a (f : MonoidAlgebra k X) := by
  simp [invariantsEquiv]

@[simp]
theorem coe_invariantsEquiv_symm (h : IsPseudoroot c s a)
    (f : (1 : CrossedCocycle (α.dualAction kˣ)).monoidAlgebraInvariants) :
    (h.invariantsEquiv.symm f : MonoidAlgebra k X) =
      MonoidAlgebra.charTwist a⁻¹ (f : MonoidAlgebra k X) := by
  rw [← MonoidAlgebra.charTwist_symm, AlgEquiv.eq_symm_apply, ← h.coe_invariantsEquiv,
    AlgEquiv.apply_symm_apply]

end Invariants

/-- The value at an ordinary orbit of the twist of an invariant is the value of the invariant at
the corresponding twisted orbit. -/
theorem evalAffineOrbit_orbitsEquiv [Monoid X] [CommSemiring k] {α : Γ →* MulAut X}
    {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ} (h : IsPseudoroot c s a)
    (O : (1 : CrossedCocycle (α.dualAction kˣ)).AffineOrbits) (f : c.monoidAlgebraInvariants) :
    c.evalAffineOrbit (h.orbitsEquiv O) f =
      (1 : CrossedCocycle (α.dualAction kˣ)).evalAffineOrbit O (h.invariantsEquiv f) := by
  obtain ⟨θ, rfl⟩ := Quotient.mk''_surjective O
  simp

section Parameter

variable [CommGroup X] [Field k] [IsAlgClosed k] [Finite Γ] {α : Γ →* MulAut X}
  {c : CrossedCocycle (α.dualAction kˣ)} {s a : X →* kˣ}

/-- **The parameter of a character of the algebra of twisted invariants**, with respect to a
pseudoroot `a`: evaluation at the twisted orbit of `θ` has as parameter the ordinary orbit of
`a⁻¹ * θ`. For the cocycle of an unramified group these are the characters of the spherical Hecke
algebra, through the unnormalized Satake isomorphism, and their Satake parameters. -/
noncomputable def parameterEquiv (h : IsPseudoroot c s a) :
    (c.monoidAlgebraInvariants →ₐ[k] k) ≃
      (1 : CrossedCocycle (α.dualAction kˣ)).AffineOrbits :=
  c.affineOrbitsEquivAlgHom.symm.trans h.orbitsEquiv.symm

@[simp]
theorem parameterEquiv_evalAffineOrbit (h : IsPseudoroot c s a) (θ : X →* kˣ) :
    h.parameterEquiv (c.evalAffineOrbit (Quotient.mk'' θ)) = Quotient.mk'' (a⁻¹ * θ) := by
  rw [parameterEquiv, Equiv.trans_apply, ← CrossedCocycle.affineOrbitsEquivAlgHom_apply,
    Equiv.symm_apply_apply, orbitsEquiv_symm_mk]

/-- The character with parameter `O` is the evaluation at `O` of the twist by the pseudoroot. -/
theorem parameterEquiv_symm_apply (h : IsPseudoroot c s a)
    (O : (1 : CrossedCocycle (α.dualAction kˣ)).AffineOrbits) (f : c.monoidAlgebraInvariants) :
    h.parameterEquiv.symm O f =
      (1 : CrossedCocycle (α.dualAction kˣ)).evalAffineOrbit O (h.invariantsEquiv f) := by
  rw [← evalAffineOrbit_orbitsEquiv, parameterEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_symm, CrossedCocycle.affineOrbitsEquivAlgHom_apply]

end Parameter

end IsPseudoroot

end TauCeti
