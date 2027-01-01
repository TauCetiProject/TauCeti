/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Algebra.MonoidAlgebra.SesquilinearForm

/-!
# Invariant sesquilinear forms on a representation

A sesquilinear form `H : V →ₗ⋆[R] V →ₗ[R] R` on the space of a representation `ρ` is **invariant**
when every `ρ g` preserves it, `H (ρ g x) (ρ g y) = H x y`.  This is the Hermitian companion of the
bilinear `TauCeti.Representation.IsInvariantForm`, and the two together are what produce a real
structure on a complex representation with Frobenius-Schur indicator `1`.

The vocabulary and the construction that produces invariant forms use only the star-semiring
algebra of the scalars, and are stated for a module over an arbitrary commutative star semiring:
the invariant forms are a submodule of all sesquilinear forms, and summing an arbitrary form over
the group makes it invariant, exactly as
`TauCeti/RepresentationTheory/InvariantForm/SumOfConjugates.lean` does for a bilinear form.

Positivity is what asks for more, and the second half of the file is over a star-ordered ring, such
as `ℝ` or `ℂ`.  Over `ℂ` a positive invariant form has to be Hermitian rather than bilinear: a
`ℂ`-bilinear form satisfies `B (I • x) (I • x) = -B x x`, so it is never positive on the diagonal
unless it vanishes there.  The sum of the coordinate Hermitian forms over the conjugates is
**positive definite**, because each summand is nonnegative and a sum of nonnegative elements
vanishes only when every summand does -- the Hermitian counterpart of the positive definiteness of a
conjugate sum over an ordered field, `Representation.posDef_toQuadraticMap_sumOfConjugatesForm`.  So
the construction gives an invariant inner product outright.

Positive semidefiniteness is Mathlib's `LinearMap.IsPosSemidef`, which packages Hermitian symmetry
`conj (H x y) = H y x` (`LinearMap.IsSymm` for the conjugation `starRingEnd R`) together with
`0 ≤ H x x`; for the order on `ℂ` use `open scoped ComplexOrder`.  Definiteness is carried
separately as `H x x ≠ 0` off the origin, which is the form the Schur-lemma argument downstream
consumes.

The positivity half takes the order of the scalars as an argument rather than working over an
`RCLike` field.  The `ComplexOrder` scope supplies two instances of the order on `ℂ`,
`Complex.partialOrder` and the one of `RCLike`, and the statements apply to both.

## Main definitions

* `Representation.IsInvariantSesqForm`: a sesquilinear form invariant for a representation, with
  its unfolding `Representation.isInvariantSesqForm_iff` and the accessor
  `Representation.IsInvariantSesqForm.apply`.
* `Representation.invariantSesqForms`: the invariant sesquilinear forms, as a submodule of all
  sesquilinear forms on `V`.
* `Representation.sumOfConjugatesSesqForm`: the sum of a sesquilinear form over the conjugates of a
  representation of a finite monoid.

## Main results

* `Representation.isInvariantSesqForm_sumOfConjugatesSesqForm`: that sum is invariant.
* `Representation.isPosSemidef_sumOfConjugatesSesqForm`: that sum is positive semidefinite if the
  form is.
* `Representation.isInvariantSesqForm_iff_of_closure_eq_top`: invariance may be tested on a
  generating set of the group.
* `Representation.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero`: **a
  representation of a finite group on a projective module over a star-ordered ring with proper star,
  for instance on a vector space over `ℝ` or `ℂ`, carries a positive definite invariant Hermitian
  form.**  This is the unitarian trick for a finite group, with the undivided sum in
  place of the average.
* `Representation.IsInvariantSesqForm.nondegenerate`: a nonzero invariant sesquilinear form on an
  irreducible representation is nondegenerate.
* `Representation.isInvariantSesqForm_comp_iff_of_surjective`: invariance may be tested after
  restriction along a surjective homomorphism.
* `Representation.IsInvariantSesqForm.comp_compl₂`: an invariant sesquilinear form pulls back to
  an invariant form along a pair of intertwining maps, and
  `Representation.Equiv.isInvariantSesqForm_comp_compl₂_iff`: along an equivalence of
  representations, invariance of the pullback is equivalent to invariance of the form. Together
  with `LinearMap.IsPosSemidef.comp_compl₂` this transports an invariant positive semidefinite
  Hermitian form to new coordinates.
* `Representation.IsInvariantSesqForm.charTwist`: an invariant sesquilinear form stays invariant
  under the twist by a character with `conj (χ g) * χ g = 1`.
* `Representation.IsInvariantSesqForm.apply_left`: the adjoint of `ρ g` for an invariant
  sesquilinear form is `ρ g⁻¹`.
* `Representation.IsInvariantSesqForm.dual_apply`: the dual representation acts on the covectors
  `H x` of an invariant sesquilinear form through `ρ`.
* `Representation.IsInvariantSesqForm.apply_asAlgebraHom_left`: a group-algebra element `a` with
  `a(g⁻¹) = conj (a(g))` is self-adjoint for an invariant sesquilinear form.
* `Representation.IsInvariantSesqForm.surjective_of_apply_self_ne_zero`: **a definite invariant
  sesquilinear form on a finite-dimensional space makes every action map surjective**, so a
  representation carrying one needs no group inverses.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), §13.2.

`Representation.IsInvariantSesqForm.apply_asAlgebraHom_left` is adapted from the group-algebra part
of `New.DescentPair.innerAt_groupAlgAction` in `src/New/UpperBound/Objects/AuxiliaryPair.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), there for the
class inner product of complex forms.
-/

public section

open TauCeti

namespace Representation

open TauCeti.Representation

/-! ### Invariant sesquilinear forms -/

section Monoid

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Monoid G] [AddCommMonoid V] [Module R V]

/-- A sesquilinear form `H` is **invariant** for a representation `ρ` when every `ρ g` preserves
it: `H (ρ g x) (ρ g y) = H x y`.  This is the Hermitian companion of
`TauCeti.Representation.IsInvariantForm`, stated pointwise because a sesquilinear form is out of
reach of `LinearMap.compl₁₂`, which asks for a form linear in its first argument. -/
def IsInvariantSesqForm (ρ : Representation R G V) (H : V →ₗ⋆[R] V →ₗ[R] R) : Prop :=
  ∀ (g : G) (x y : V), H (ρ g x) (ρ g y) = H x y

variable {ρ : Representation R G V} {H K : V →ₗ⋆[R] V →ₗ[R] R}

/-- A sesquilinear form is invariant for `ρ` exactly when it satisfies the pointwise equation
`H (ρ g x) (ρ g y) = H x y`. -/
theorem isInvariantSesqForm_iff :
    IsInvariantSesqForm ρ H ↔ ∀ (g : G) (x y : V), H (ρ g x) (ρ g y) = H x y := (Iff.rfl)

/-- An invariant sesquilinear form takes the same value on `ρ g x` and `ρ g y` as it does on `x`
and `y`. -/
@[grind =]
theorem IsInvariantSesqForm.apply (hH : IsInvariantSesqForm ρ H) (g : G) (x y : V) :
    H (ρ g x) (ρ g y) = H x y :=
  isInvariantSesqForm_iff.mp hH g x y

/-- The invariant sesquilinear forms of `ρ`, as a submodule of all sesquilinear forms on `V`. -/
def invariantSesqForms (ρ : Representation R G V) : Submodule R (V →ₗ⋆[R] V →ₗ[R] R) where
  carrier := {H | IsInvariantSesqForm ρ H}
  add_mem' hH hK g x y := by
    simp only [LinearMap.add_apply, IsInvariantSesqForm.apply hH g x y,
      IsInvariantSesqForm.apply hK g x y]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hH g x y := by
    simp only [LinearMap.smul_apply, IsInvariantSesqForm.apply hH g x y]

/-- Membership in `Representation.invariantSesqForms` is invariance. -/
@[simp]
theorem mem_invariantSesqForms : H ∈ invariantSesqForms ρ ↔ IsInvariantSesqForm ρ H := Iff.rfl

/-- The zero form is invariant. -/
@[simp]
theorem isInvariantSesqForm_zero : IsInvariantSesqForm ρ (0 : V →ₗ⋆[R] V →ₗ[R] R) :=
  fun _ _ _ => rfl

/-- A sum of invariant sesquilinear forms is invariant. -/
theorem IsInvariantSesqForm.add (hH : IsInvariantSesqForm ρ H) (hK : IsInvariantSesqForm ρ K) :
    IsInvariantSesqForm ρ (H + K) :=
  (invariantSesqForms ρ).add_mem hH hK

/-- A scalar multiple of an invariant sesquilinear form is invariant. -/
theorem IsInvariantSesqForm.smul (c : R) (hH : IsInvariantSesqForm ρ H) :
    IsInvariantSesqForm ρ (c • H) :=
  (invariantSesqForms ρ).smul_mem c hH

/-- Restricting a representation along a monoid homomorphism keeps its invariant sesquilinear
forms invariant. -/
theorem IsInvariantSesqForm.comp {G' : Type*} [Monoid G'] (hH : IsInvariantSesqForm ρ H)
    (f : G' →* G) : IsInvariantSesqForm (ρ.comp f) H :=
  isInvariantSesqForm_iff.mpr fun g x y ↦ by simpa using hH.apply (f g) x y

/-- An invariant sesquilinear form is invariant under the twist of the representation by a linear
character whose values are unitary, `conj (χ g) * χ g = 1`. -/
theorem IsInvariantSesqForm.charTwist (hH : IsInvariantSesqForm ρ H) {χ : G →* Rˣ}
    (hχ : ∀ g, starRingEnd R (χ g : R) * χ g = 1) :
    IsInvariantSesqForm (Representation.charTwist χ ρ) H :=
  isInvariantSesqForm_iff.mpr fun g x y ↦ by
    rw [charTwist_apply_apply, charTwist_apply_apply, LinearMap.map_smulₛₗ₂, map_smul, hH.apply,
      smul_smul, hχ, one_smul]

/-- Invariance of a sesquilinear form may be tested after restricting the representation along a
surjective homomorphism. -/
theorem isInvariantSesqForm_comp_iff_of_surjective {G' : Type*} [Monoid G'] {f : G' →* G}
    (hf : Function.Surjective f) :
    IsInvariantSesqForm (ρ.comp f) H ↔ IsInvariantSesqForm ρ H := by
  simp [isInvariantSesqForm_iff, hf.forall]

/-- **Invariant sesquilinear forms pull back along intertwining maps.** If `f` and `f'` intertwine
`ρ` with `σ` and `H` is `σ`-invariant, then `(x, y) ↦ H (f x) (f' y)` is `ρ`-invariant. The maps
need not be injective; if both are the inclusion of a subrepresentation, this is the restriction of
`H`. -/
theorem IsInvariantSesqForm.comp_compl₂ {W : Type*} [AddCommMonoid W] [Module R W]
    {σ : Representation R G W} {H : W →ₗ⋆[R] W →ₗ[R] R} (hH : IsInvariantSesqForm σ H)
    (f f' : ρ.IntertwiningMap σ) :
    IsInvariantSesqForm ρ ((H.comp f.toLinearMap).compl₂ f'.toLinearMap) :=
  isInvariantSesqForm_iff.mpr fun g x y ↦ by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
      f.isIntertwining, f'.isIntertwining, hH.apply]

/-- **Invariant sesquilinear forms transport along equivalences of representations.** For an
equivalence `φ` from `ρ` to `σ`, the pullback `(x, y) ↦ H (φ x) (φ y)` of a sesquilinear form `H`
on the space of `σ` is `ρ`-invariant exactly when `H` is `σ`-invariant. Applied to `φ.symm`, this
says that a `ρ`-invariant form `K` gives the `σ`-invariant form `(x, y) ↦ K (φ⁻¹ x) (φ⁻¹ y)`. -/
theorem Equiv.isInvariantSesqForm_comp_compl₂_iff {W : Type*} [AddCommMonoid W] [Module R W]
    {σ : Representation R G W} {H : W →ₗ⋆[R] W →ₗ[R] R} (φ : ρ.Equiv σ) :
    IsInvariantSesqForm ρ ((H.comp φ.toLinearMap).compl₂ φ.toLinearMap) ↔
      IsInvariantSesqForm σ H := by
  refine ⟨fun hH ↦ isInvariantSesqForm_iff.mpr fun g x y ↦ ?_, fun hH ↦ hH.comp_compl₂ _ _⟩
  obtain ⟨x, rfl⟩ := φ.surjective x
  obtain ⟨y, rfl⟩ := φ.surjective y
  have h := hH.apply g x y
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
    φ.toIntertwiningMap.isIntertwining, coe_toIntertwiningMap] at h
  exact h

variable [Fintype G]

/-- The **sum of a sesquilinear form over the conjugates** of a representation of a finite monoid,
`∑ g, H (ρ g ·) (ρ g ·)`.  No division by the order of the monoid is performed, exactly as in
`TauCeti.Representation.sumOfConjugatesForm` for a bilinear form; when `G` is a group the plain sum
is already invariant. -/
def sumOfConjugatesSesqForm (ρ : Representation R G V) (H : V →ₗ⋆[R] V →ₗ[R] R) :
    V →ₗ⋆[R] V →ₗ[R] R :=
  ∑ g : G, (H.comp (ρ g)).compl₂ (ρ g)

@[simp]
theorem sumOfConjugatesSesqForm_apply (ρ : Representation R G V) (H : V →ₗ⋆[R] V →ₗ[R] R)
    (x y : V) : sumOfConjugatesSesqForm ρ H x y = ∑ g : G, H (ρ g x) (ρ g y) := by
  simp [sumOfConjugatesSesqForm]

/-- The sum over the conjugates of a Hermitian form is Hermitian. -/
theorem isSymm_sumOfConjugatesSesqForm (hH : H.IsSymm) : (sumOfConjugatesSesqForm ρ H).IsSymm where
  eq x y := by
    simpa only [sumOfConjugatesSesqForm_apply, map_sum] using
      Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => hH.eq (ρ g x) (ρ g y)

end Monoid

section GeneratingSet

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [AddCommMonoid V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- **Invariance of a sesquilinear form may be tested on a generating set**: if `s` generates `G`,
the form `H` is invariant exactly when every `ρ g` with `g ∈ s` preserves it. Positivity of `H`
plays no role. -/
theorem isInvariantSesqForm_iff_of_closure_eq_top {s : Set G} (hs : Subgroup.closure s = ⊤) :
    IsInvariantSesqForm ρ H ↔ ∀ g ∈ s, ∀ x y, H (ρ g x) (ρ g y) = H x y :=
  isInvariantSesqForm_iff.trans
    (forall_apply_apply_eq_iff_of_closure_eq_top ρ hs fun x y ↦ H x y)

end GeneratingSet

/-! ### Surjectivity of the action -/

section Surjective

variable {R G V : Type*} [Field R] [StarRing R] [Monoid G] [AddCommGroup V] [Module R V]
  [FiniteDimensional R V] {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- **A definite invariant sesquilinear form makes the action surjective.**  Invariance carries the
self-pairing of `ρ g x` back to that of `x`, so definiteness makes `ρ g` injective, and on a
finite-dimensional space an injective endomorphism is surjective.  A representation carrying such a
form therefore needs no group inverses: an argument that would use `ρ g⁻¹` to move a vector into
the image of `ρ g` can use this instead, and so applies to a representation of a mere monoid. -/
theorem IsInvariantSesqForm.surjective_of_apply_self_ne_zero (hH : IsInvariantSesqForm ρ H)
    (hdef : ∀ x : V, x ≠ 0 → H x x ≠ 0) (g : G) : Function.Surjective (ρ g) := by
  refine LinearMap.injective_iff_surjective.mp ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  refine hdef x hne ?_
  have h := hH.apply g x x
  rw [hx] at h
  simpa using h.symm

end Surjective

/-! ### Invariance of the conjugate sum -/

section Group

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [Fintype G] [AddCommMonoid V]
  [Module R V]

/-- The sum of a sesquilinear form over the conjugates of a representation of a finite group is
invariant: translating the summation index by `h` moves the sum for `ρ h x` and `ρ h y` back to the
sum for `x` and `y`. -/
@[simp]
theorem isInvariantSesqForm_sumOfConjugatesSesqForm (ρ : Representation R G V)
    (H : V →ₗ⋆[R] V →ₗ[R] R) : IsInvariantSesqForm ρ (sumOfConjugatesSesqForm ρ H) := by
  intro h x y
  simp only [sumOfConjugatesSesqForm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  simp [map_mul, mul_apply_eq_comp]

end Group

/-! ### Group-algebra elements -/

section GroupAlgebra

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [AddCommMonoid V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- The adjoint of `ρ g` for an invariant sesquilinear form is `ρ g⁻¹`. -/
theorem IsInvariantSesqForm.apply_left (hH : IsInvariantSesqForm ρ H) (g : G) (x y : V) :
    H (ρ g x) y = H x (ρ g⁻¹ y) := by
  rw [← hH.apply g x (ρ g⁻¹ y), self_inv_apply]

/-- For an invariant sesquilinear form `H`, the dual representation acts on the covector `H x`
through `ρ`: `ρ.dual g (H x) = H (ρ g x)`. -/
theorem IsInvariantSesqForm.dual_apply (hH : IsInvariantSesqForm ρ H) (g : G) (x : V) :
    ρ.dual g (H x) = H (ρ g x) :=
  LinearMap.ext fun y ↦ by
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      ← hH.apply_left]

/-- **A nonzero invariant sesquilinear form on an irreducible representation is nondegenerate**: its
left and right radicals are subrepresentations. The bilinear case is
`TauCeti.Representation.IsInvariantForm.nondegenerate`. -/
theorem IsInvariantSesqForm.nondegenerate {k V : Type*} [Field k] [StarRing k] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} {H : V →ₗ⋆[k] V →ₗ[k] k} [ρ.IsIrreducible]
    (hH : IsInvariantSesqForm ρ H) (hH0 : H ≠ 0) : H.Nondegenerate := by
  let L : Subrepresentation ρ := ⟨LinearMap.ker H, fun g x hx ↦ LinearMap.ext fun y ↦ by
    rw [hH.apply_left, LinearMap.mem_ker.1 hx]; simp⟩
  let M : Subrepresentation ρ := ⟨LinearMap.ker H.flip, fun g y hy ↦ LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hy) (ρ g⁻¹ x)
    rw [LinearMap.flip_apply] at h ⊢
    rw [← hH.apply g⁻¹, inv_self_apply, h]; simp⟩
  have hL : L = ⊥ := (eq_bot_or_eq_top L).resolve_right fun h ↦ hH0 <| LinearMap.ker_eq_top.1 <|
    (congrArg (·.toSubmodule) h).trans Subrepresentation.toSubmodule_top
  have hM : M = ⊥ := (eq_bot_or_eq_top M).resolve_right fun h ↦ by
    have h0 : H.flip = 0 := LinearMap.ker_eq_top.1 <|
      (congrArg (·.toSubmodule) h).trans Subrepresentation.toSubmodule_top
    exact hH0 (LinearMap.ext₂ fun x y ↦ by simpa using LinearMap.congr_fun₂ h0 y x)
  exact ⟨LinearMap.separatingLeft_iff_ker_eq_bot.2 <|
      (congrArg (·.toSubmodule) hL).trans Subrepresentation.toSubmodule_bot,
    LinearMap.separatingRight_iff_flip_ker_eq_bot.2 <|
      (congrArg (·.toSubmodule) hM).trans Subrepresentation.toSubmodule_bot⟩

/-- **A conjugate-symmetric group-algebra element is self-adjoint for an invariant sesquilinear
form.** If `H` is invariant under `ρ` and `a(g⁻¹) = conj (a(g))` for every `g`, then
`H (ρ(a) x) y = H x (ρ(a) y)`. -/
theorem IsInvariantSesqForm.apply_asAlgebraHom_left (hH : IsInvariantSesqForm ρ H)
    {a : MonoidAlgebra R G} (ha : ∀ g, a.coeff g⁻¹ = star (a.coeff g)) (x y : V) :
    H (ρ.asAlgebraHom a x) y = H x (ρ.asAlgebraHom a y) := by
  -- The support of `a` is closed under inversion, so inversion reindexes the two sums.
  have hsupp : ∀ g ∈ a.coeff.support, g⁻¹ ∈ a.coeff.support := fun g hg ↦ by
    rw [Finsupp.mem_support_iff, ha, star_ne_zero]
    exact Finsupp.mem_support_iff.mp hg
  simp only [asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smulₛₗ, LinearMap.smul_apply]
  refine Finset.sum_nbij' (·⁻¹) (·⁻¹) hsupp hsupp (by simp) (by simp) fun g _ ↦ ?_
  simp [ha, hH.apply_left, starRingEnd_apply]

end GroupAlgebra


/-! ### Positivity of the conjugate sum -/

section Positivity

variable {R G V : Type*} [CommSemiring R] [StarRing R] [PartialOrder R] [IsOrderedAddMonoid R]
  [Monoid G] [Fintype G] [AddCommMonoid V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- The sum over the conjugates of a nonnegative form is nonnegative. -/
theorem isNonneg_sumOfConjugatesSesqForm (hH : H.IsNonneg) :
    (sumOfConjugatesSesqForm ρ H).IsNonneg where
  nonneg x := by
    rw [sumOfConjugatesSesqForm_apply]
    exact Finset.sum_nonneg fun g _ => hH.nonneg (ρ g x)

/-- The sum over the conjugates of a positive semidefinite form is positive semidefinite. -/
theorem isPosSemidef_sumOfConjugatesSesqForm (hH : H.IsPosSemidef) :
    (sumOfConjugatesSesqForm ρ H).IsPosSemidef where
  isSymm := isSymm_sumOfConjugatesSesqForm hH.isSymm
  isNonneg := isNonneg_sumOfConjugatesSesqForm hH.isNonneg

/-- A vector with vanishing self-pairing for the conjugate sum of a nonnegative form already has
vanishing self-pairing for the form itself: the summand at `g = 1` is one of the nonnegative
summands of a vanishing sum. -/
theorem apply_self_eq_zero_of_sumOfConjugatesSesqForm_apply_self_eq_zero (hH : H.IsNonneg) {x : V}
    (hx : sumOfConjugatesSesqForm ρ H x x = 0) : H x x = 0 := by
  rw [sumOfConjugatesSesqForm_apply] at hx
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g (_ : g ∈ Finset.univ) => hH.nonneg (ρ g x))).mp hx 1 (Finset.mem_univ 1)
  simpa using h1

end Positivity

/-! ### The coordinate Hermitian form and the unitarian trick -/

section Existence

variable {R G V : Type*} [CommSemiring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
  [IsProperStar R] [Group G] [Finite G] [AddCommMonoid V] [Module R V] [Module.Projective R V]

/-- **A representation of a finite group carries a positive definite invariant Hermitian form**, on
a projective module over a star-ordered ring with proper star, for instance on a vector space over
`ℝ` or `ℂ`: some `ρ`-invariant sesquilinear form on `V` is positive semidefinite and nonzero at
every nonzero vector.  The module `V` need not be finitely generated.

This is the unitarian trick for a finite group, with the undivided sum over the group in place of
the average, so no invertibility of the group order is needed.  Its bilinear counterpart over an
ordered field is `Representation.exists_isInvariantForm_isSymm_ne_zero`; over `ℂ` the form has to be
Hermitian, since a `ℂ`-bilinear form satisfies `B (I • x) (I • x) = -B x x` and so cannot be
positive on the diagonal. -/
theorem exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero (ρ : Representation R G V) :
    ∃ H : V →ₗ⋆[R] V →ₗ[R] R,
      IsInvariantSesqForm ρ H ∧ H.IsPosSemidef ∧ ∀ x : V, x ≠ 0 → H x x ≠ 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- Embed `V` in a free module by `s`, and sum the form `H₀ x y = ∑ i, conj (s x i) * s y i` over
  -- the conjugates; the sum stays nonnegative, and definite by its summand at `g = 1`.
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective R V›
  let e := (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ s
  have he : Function.Injective e :=
    (MonoidAlgebra.coeffLinearEquiv R).symm.injective.comp hs.injective
  set H₀ : V →ₗ⋆[R] V →ₗ[R] R :=
    (MonoidAlgebra.sesqForm.compl₂ e).comp e
  have hH₀nonneg : H₀.IsNonneg := ⟨fun x => MonoidAlgebra.sesqForm_self_nonneg (e x)⟩
  have hH₀symm : H₀.IsSymm := ⟨fun x y => by
    simp only [H₀, LinearMap.comp_apply, LinearMap.compl₂_apply, starRingEnd_apply,
      MonoidAlgebra.star_sesqForm]⟩
  have hH₀def : ∀ x : V, H₀ x x = 0 → x = 0 := fun x hx =>
    (map_eq_zero_iff e he).mp (MonoidAlgebra.sesqForm_self_eq_zero.mp hx)
  refine ⟨sumOfConjugatesSesqForm ρ H₀, isInvariantSesqForm_sumOfConjugatesSesqForm ρ H₀,
    isPosSemidef_sumOfConjugatesSesqForm ⟨hH₀symm, hH₀nonneg⟩, fun x hx hzero => hx ?_⟩
  exact hH₀def x
    (apply_self_eq_zero_of_sumOfConjugatesSesqForm_apply_self_eq_zero hH₀nonneg hzero)

end Existence

end Representation
