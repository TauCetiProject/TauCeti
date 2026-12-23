/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
public import TauCeti.RepresentationTheory.NormSplit.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Unramified.Field

/-!
# Higman's criterion for modules over a group algebra

Let `Δ` be a finite group and `R` a semiring. An `R[Δ]`-module `P` satisfies Higman's criterion if
some additive endomorphism `τ` of `P` has `∑ g, g • τ (g⁻¹ • x) = x` for every `x`; following
Higman, such a module is called Higman-projective. The scalars of `R` play no role, so `τ` is only
asked to be additive.

When `P` is killed by `n`, that is, a `ZMod n`-module, additive maps of `P` are `ZMod n`-linear,
and the criterion says that the identity of `P` is a norm for the conjugation action of `Δ` on
`End_{ZMod n}(P)`. For `R = ZMod ℓ` with `ℓ` prime, this norm condition characterizes the
projective modules (`Rep.projective_iff_id_mem_range_norm_linHom`).

Over a separable base, the criterion is projectivity. Over any commutative ring `k`, a projective
`k[Δ]`-module is Higman-projective. Conversely, if `k` is a formally unramified `ZMod n`-algebra of
essentially finite type, such as a finite field of characteristic `n`, a Higman-projective
`k[Δ]`-module that is projective over `k` is projective over `k[Δ]`. So for a finite field `k`, an
`R[Δ]`-module that is also a `k[Δ]`-module with the same action of `Δ`, for instance because `R`
acts through a quotient `R → k`, satisfies Higman's criterion exactly when it is a projective
`k[Δ]`-module; for `k = ZMod ℓ` this is projectivity over `𝔽_ℓ[Δ]`.

## Main definitions

* `TauCeti.IsHigmanProjective`: an `R[Δ]`-module satisfies Higman's criterion.
* `TauCeti.zmodGroupAlgebraModule`: the `ZMod ℓ[Δ]`-module structure on an `R[Δ]`-module that is
  a `ZMod ℓ`-module, through the action of `Δ` alone (`TauCeti.zmodRepresentation`).

## Main results

* `TauCeti.isHigmanProjective_iff`, `TauCeti.isHigmanProjective_iff'`: the criterion in terms of
  its witness `τ`, as `∑ g, g • τ (g⁻¹ • x) = x` and as `∑ g, g⁻¹ • τ (g • x) = x`.
* `TauCeti.isHigmanProjective_iff_of_smul_eq`: the criterion depends only on the action of `Δ`.
* `TauCeti.of_smul_sum_smul_trace_eq_add`: averaging along an orbit with a Higman trace turns a
  function moved by `g` up to a constant `c` into an element moved by `g` exactly by `c`.
* `TauCeti.isHigmanProjective_iff_id_mem_range_norm_linHom`: for a module killed by `n`, the
  criterion says that the identity is a norm for the conjugation action on `End_{ZMod n}(P)`.
* `TauCeti.isHigmanProjective_of_sum_eq_one`: functions `Y → A` on a `Δ`-set with the diagonal
  action, with `A` killed by `ℓ`, are Higman-projective when some `a : Y → ZMod ℓ` has
  `∑ g, a (g⁻¹ • y) = 1` for every `y`.
* `TauCeti.isHigmanProjective_of_moduleProjective`: a projective `k[Δ]`-module is
  Higman-projective.
* `TauCeti.isHigmanProjective_iff_moduleProjective`: over a formally unramified `ZMod n`-algebra
  `k` of essentially finite type, a `k[Δ]`-module projective over `k` is Higman-projective if and
  only if it is projective over `k[Δ]`.
* `TauCeti.isHigmanProjective_iff_moduleProjective_of_finite`,
  `TauCeti.isHigmanProjective_iff_moduleProjective_of_smul_eq`: the same over a finite field `k`,
  and for an `R[Δ]`-module on which `Δ` acts through a `k[Δ]`-module structure.

## Provenance

`TauCeti.of_smul_sum_smul_trace_eq_add` is adapted from `Representation.apply_sum_trace_eq_add`
(file `src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There it is stated for a `Representation ℤ Δ V`; here
`R[Δ]` acts distributively on `P`, for instance through an `R[Δ]`-module structure, and for a
module the trace condition is the witness of `TauCeti.IsHigmanProjective`.

`TauCeti.isHigmanProjective_of_sum_eq_one` is adapted from
`New.DiscreteModule.isHigmanProjective_diagonalPermModule` in
`src/Lib/General/Algebra/CartanMap.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic,
PBC). There `Δ` is a quotient of a profinite group and `a` is any function with
`∑ g, a (g⁻¹ • y) = 1` for every `y`. For instance, `a` can be the indicator of a set of
representatives of the `Δ`-orbits on `Y`, with the value at each representative `y` the inverse
in `ℤ/ℓ` of the order of the stabiliser of `y`, when these orders are prime to `ℓ`.

## References

* D. G. Higman, *Modules with a group of operators*, Duke Math. J. 21 (1954), 369–376.
* P. Webb, *A Course in Finite Group Representation Theory*, Proposition 11.3.4, pp. 198–199
  (the case `H = 1`).
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

section Semiring

variable (R Δ P : Type*) [Semiring R] [Group Δ] [Fintype Δ] [AddCommMonoid P] [Module R[Δ] P]

/-- An `R[Δ]`-module `P` is **Higman-projective**, that is, satisfies Higman's criterion, if some
additive endomorphism `τ` of `P` has `∑ g, g • τ (g⁻¹ • x) = x` for every `x`. -/
def IsHigmanProjective : Prop :=
  ∃ τ : P →+ P, ∀ x : P, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x

/-- Higman's criterion holds when some additive `τ` has `∑ g, g • τ (g⁻¹ • x) = x`. -/
theorem isHigmanProjective_iff : IsHigmanProjective R Δ P ↔
    ∃ τ : P →+ P, ∀ x : P,
      ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x :=
  Iff.rfl

/-- Higman's criterion holds when some additive `τ` has `∑ g, g⁻¹ • τ (g • x) = x`. -/
theorem isHigmanProjective_iff' : IsHigmanProjective R Δ P ↔
    ∃ τ : P →+ P, ∀ x : P,
      ∑ g : Δ, MonoidAlgebra.of R Δ g⁻¹ • τ (MonoidAlgebra.of R Δ g • x) = x := by
  refine (isHigmanProjective_iff R Δ P).trans <| exists_congr fun τ ↦ forall_congr' fun x ↦ ?_
  rw [← Equiv.sum_comp (Equiv.inv Δ)]
  simp only [Equiv.inv_apply, inv_inv]

variable {R Δ P} in
/-- Higman's criterion depends only on the action of `Δ`: it holds for an `R[Δ]`-module exactly
when it holds for an `S[Δ]`-module structure on the same group in which `Δ` acts in the same
way. -/
theorem isHigmanProjective_iff_of_smul_eq {S : Type*} [Semiring S] [Module S[Δ] P]
    (h : ∀ (g : Δ) (x : P), MonoidAlgebra.of R Δ g • x = MonoidAlgebra.of S Δ g • x) :
    IsHigmanProjective R Δ P ↔ IsHigmanProjective S Δ P := by
  simp only [isHigmanProjective_iff, h]

variable {R Δ P} in
omit [Module R[Δ] P] in
/-- **Averaging with a Higman trace.** Let `R[Δ]` act distributively on `P`, for instance through
an `R[Δ]`-module structure, and let `τ` satisfy the trace condition `∑ g, g • τ (g⁻¹ • x) = x` of
Higman's criterion. Let `X` be a `Δ`-set, and let `F : X → P` satisfy `g • F x = F (g • x) + c`
for all `x`, for some `g : Δ` and `c : P`. Then `g` moves the average
`∑ δ, δ • τ (δ⁻¹ • F (δ • x₀))` of `F` along the orbit of `x₀` by `c`. -/
theorem of_smul_sum_smul_trace_eq_add [DistribMulAction R[Δ] P] {X : Type*} [MulAction Δ X]
    (τ : P →+ P)
    (hτ : ∀ x : P, ∑ g : Δ, MonoidAlgebra.of R Δ g • τ (MonoidAlgebra.of R Δ g⁻¹ • x) = x)
    (F : X → P) (x₀ : X) (g : Δ) (c : P)
    (hF : ∀ x : X, MonoidAlgebra.of R Δ g • F x = F (g • x) + c) :
    MonoidAlgebra.of R Δ g •
        ∑ δ : Δ, MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) =
      ∑ δ : Δ, MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) + c := by
  -- each term is moved to the term at `g * δ`, plus the term of the average of `c` at `g * δ`
  have h_shift (δ : Δ) :
      MonoidAlgebra.of R Δ g •
          MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) =
        MonoidAlgebra.of R Δ (g * δ) •
            τ (MonoidAlgebra.of R Δ (g * δ)⁻¹ • F ((g * δ) • x₀)) +
          MonoidAlgebra.of R Δ (g * δ) • τ (MonoidAlgebra.of R Δ (g * δ)⁻¹ • c) := by
    rw [← smul_add, ← map_add, ← smul_add, mul_smul g δ x₀, ← hF, mul_inv_rev, map_mul,
      map_mul, mul_smul, mul_smul, ← mul_smul (MonoidAlgebra.of R Δ g⁻¹), ← map_mul,
      inv_mul_cancel, map_one, one_smul]
  rw [Finset.smul_sum, Fintype.sum_equiv (Equiv.mulLeft g) _
    (fun δ ↦ MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • F (δ • x₀)) +
      MonoidAlgebra.of R Δ δ • τ (MonoidAlgebra.of R Δ δ⁻¹ • c)) h_shift,
    Finset.sum_add_distrib, hτ c]

end Semiring

variable {R Δ P : Type*} [Semiring R] [Group Δ] [Fintype Δ] [AddCommGroup P] [Module R[Δ] P]

/-- **Higman's criterion as a norm condition.** For an `R[Δ]`-module `P` killed by `n`, Higman's
criterion says that the identity of `P` is the norm of a `ZMod n`-linear endomorphism for the
conjugation action of `Δ`, acting on `P` through `R[Δ]`. -/
theorem isHigmanProjective_iff_id_mem_range_norm_linHom (n : ℕ) [Module (ZMod n) P] :
    IsHigmanProjective R Δ P ↔ LinearMap.id ∈ LinearMap.range (Representation.linHom
      ((Module.toModuleEnd (ZMod n) (S := R[Δ]) P).toMonoidHom.comp (MonoidAlgebra.of R Δ))
      ((Module.toModuleEnd (ZMod n) (S := R[Δ]) P).toMonoidHom.comp
        (MonoidAlgebra.of R Δ))).norm := by
  rw [isHigmanProjective_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.toZModLinearMap n, LinearMap.ext fun x ↦ ?_⟩
    simp only [Representation.norm_linHom_apply, LinearMap.id_apply, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Module.toModuleEnd_apply,
      DistribSMul.toLinearMap_apply, AddMonoidHom.coe_toZModLinearMap]
    exact hτ x
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.toAddMonoidHom, fun x ↦ ?_⟩
    have h := LinearMap.congr_fun hφ x
    simp only [Representation.norm_linHom_apply, LinearMap.id_apply, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Module.toModuleEnd_apply,
      DistribSMul.toLinearMap_apply] at h
    exact h

/-- **Higman's criterion for a module of functions.** Let `R[Δ]` act on an abelian group `A`
killed by `ℓ`, and on `P`, identified by `e` with the functions `Y → A` on a `Δ`-set `Y` with the
diagonal action. If some `a : Y → ℤ/ℓ` has `∑ g, a (g⁻¹ • y) = 1` for every `y`, then `P` is
Higman-projective: the trace condition holds for multiplication of the values by `a`. -/
theorem isHigmanProjective_of_sum_eq_one {Y A : Type*} [MulAction Δ Y] [AddCommGroup A]
    [Module R[Δ] A] {ℓ : ℕ}
    (hℓ : ∀ x : A, ℓ • x = 0) (e : P ≃+ (Y → A))
    (he : ∀ (g : Δ) (p : P) (y : Y),
      e (MonoidAlgebra.of R Δ g • p) y = MonoidAlgebra.of R Δ g • e p (g⁻¹ • y))
    (a : Y → ZMod ℓ) (ha : ∀ y : Y, ∑ g : Δ, a (g⁻¹ • y) = 1) :
    IsHigmanProjective R Δ P := by
  let : Module (ZMod ℓ) A := AddCommGroup.zmodModule hℓ
  -- multiply the values by `a`
  let m : (Y → A) →+ (Y → A) :=
    { toFun := fun f y ↦ a y • f y
      map_zero' := funext fun _ ↦ smul_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _ }
  refine (isHigmanProjective_iff R Δ P).2
    ⟨e.symm.toAddMonoidHom.comp (m.comp e.toAddMonoidHom), fun p ↦ e.injective ?_⟩
  funext y
  have hterm (g : Δ) :
      e (MonoidAlgebra.of R Δ g • e.symm (m (e (MonoidAlgebra.of R Δ g⁻¹ • p)))) y =
        a (g⁻¹ • y) • e p y := by
    rw [he, AddEquiv.apply_symm_apply]
    -- `m` multiplies the value at `g⁻¹ • y` by `a (g⁻¹ • y)`
    change MonoidAlgebra.of R Δ g • (a (g⁻¹ • y) • e (MonoidAlgebra.of R Δ g⁻¹ • p) (g⁻¹ • y)) = _
    rw [he, inv_inv, smul_inv_smul,
      ← DistribSMul.toAddMonoidHom_apply (A := A) (MonoidAlgebra.of R Δ g), ZMod.map_smul,
      DistribSMul.toAddMonoidHom_apply, ← mul_smul, ← map_mul, mul_inv_cancel, map_one,
      one_smul]
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, map_sum,
    Finset.sum_apply, hterm, ← Finset.sum_smul, ha, one_smul]

section Projective

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [Module k[G] V] [IsScalarTower k k[G] V]

/-- A projective `k[G]`-module is Higman-projective. -/
theorem isHigmanProjective_of_moduleProjective [Module.Projective k[G] V] :
    IsHigmanProjective k G V := by
  obtain ⟨φ, hφ⟩ := exists_sumOfConjugates_eq_id_of_moduleProjective (k := k) (G := G) (V := V)
  refine (isHigmanProjective_iff' k G V).2 ⟨φ.toAddMonoidHom, fun x ↦ ?_⟩
  simpa [LinearMap.sumOfConjugates_apply, LinearMap.conjugate_apply] using LinearMap.congr_fun hφ x

/-- Let `k` be a formally unramified `ZMod n`-algebra of essentially finite type. A
Higman-projective `k[G]`-module that is projective over `k` is projective over `k[G]`. -/
theorem moduleProjective_of_isHigmanProjective (n : ℕ) [Algebra (ZMod n) k]
    [Algebra.FormallyUnramified (ZMod n) k] [Algebra.EssFiniteType (ZMod n) k]
    [Module.Projective k V] (h : IsHigmanProjective k G V) : Module.Projective k[G] V := by
  let : Module (ZMod n) V := Module.compHom V (algebraMap (ZMod n) k)
  have := IsScalarTower.of_compHom (ZMod n) k V
  obtain ⟨τ, hτ⟩ := (isHigmanProjective_iff' k G V).1 h
  exact moduleProjective_of_sumOfConjugates_eq_id
    (sumOfConjugates_extendScalars_eq_id (φ := τ.toZModLinearMap n) fun v ↦ by simpa using hτ v)

/-- **Higman's criterion.** Let `k` be a formally unramified `ZMod n`-algebra of essentially finite
type, such as a finite field of characteristic `n`. A `k[G]`-module that is projective over `k` is
Higman-projective if and only if it is projective over `k[G]`. -/
theorem isHigmanProjective_iff_moduleProjective (n : ℕ) [Algebra (ZMod n) k]
    [Algebra.FormallyUnramified (ZMod n) k] [Algebra.EssFiniteType (ZMod n) k]
    [Module.Projective k V] : IsHigmanProjective k G V ↔ Module.Projective k[G] V :=
  ⟨moduleProjective_of_isHigmanProjective n, fun _ ↦ isHigmanProjective_of_moduleProjective⟩

end Projective

section FiniteField

variable {k G V : Type*} [Field k] [Finite k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [Module k[G] V] [IsScalarTower k k[G] V]

/-- **Higman's criterion over a finite field.** A module over the group algebra `k[G]` of a finite
group over a finite field `k` is Higman-projective if and only if it is projective. -/
theorem isHigmanProjective_iff_moduleProjective_of_finite :
    IsHigmanProjective k G V ↔ Module.Projective k[G] V := by
  let := ZMod.algebra k (ringChar k)
  have := Fact.mk (CharP.prime_ringChar k)
  have : Module.Finite (ZMod (ringChar k)) k := .of_finite
  have := Algebra.FormallyUnramified.of_isSeparable (ZMod (ringChar k)) k
  exact isHigmanProjective_iff_moduleProjective (ringChar k)

/-- **Higman's criterion through a finite field.** Let `V` be an `R[G]`-module and `k` a finite
field such that `V` is also a `k[G]`-module on which `G` acts in the same way, for instance
because `R` acts on `V` through a quotient `R → k`. Then `V` satisfies Higman's criterion if and
only if it is a projective `k[G]`-module. -/
theorem isHigmanProjective_iff_moduleProjective_of_smul_eq {R : Type*} [Semiring R]
    [Module R[G] V]
    (h : ∀ (g : G) (x : V), MonoidAlgebra.of R G g • x = MonoidAlgebra.of k G g • x) :
    IsHigmanProjective R G V ↔ Module.Projective k[G] V :=
  (isHigmanProjective_iff_of_smul_eq h).trans isHigmanProjective_iff_moduleProjective_of_finite

end FiniteField

section ZModGroupAlgebra

variable (R Δ P : Type*) [Semiring R] [Monoid Δ] [AddCommGroup P] [Module R[Δ] P]
  (ℓ : ℕ) [Module (ZMod ℓ) P]

/-- The representation of `Δ` over `ZMod ℓ` on an `R[Δ]`-module that is a `ZMod ℓ`-module: `g`
acts as `MonoidAlgebra.of R Δ g`, which is `ZMod ℓ`-linear. -/
noncomputable def zmodRepresentation : Representation (ZMod ℓ) Δ P :=
  (Module.toModuleEnd (ZMod ℓ) (S := R[Δ]) P).toMonoidHom.comp (MonoidAlgebra.of R Δ)

/-- In `TauCeti.zmodRepresentation`, `g` acts as `MonoidAlgebra.of R Δ g`. -/
@[simp]
theorem zmodRepresentation_apply (g : Δ) (x : P) :
    zmodRepresentation R Δ P ℓ g x = MonoidAlgebra.of R Δ g • x := by
  simp [zmodRepresentation]

/-- The `ZMod ℓ[Δ]`-module structure on an `R[Δ]`-module that is a `ZMod ℓ`-module, through the
action of `Δ` alone. It is not an instance: it would make a second `Module` structure on `P` over
the group algebra. -/
noncomputable abbrev zmodGroupAlgebraModule : Module (ZMod ℓ)[Δ] P :=
  Module.compHom P (zmodRepresentation R Δ P ℓ).asAlgebraHom.toRingHom

/-- In `TauCeti.zmodGroupAlgebraModule`, an element `a` of `ZMod ℓ[Δ]` acts through the algebra
map of `TauCeti.zmodRepresentation`. -/
theorem zmodGroupAlgebraModule_smul_def (a : (ZMod ℓ)[Δ]) (x : P) :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    a • x = (zmodRepresentation R Δ P ℓ).asAlgebraHom a x :=
  -- `Module.compHom` acts through the given ring map; Mathlib states no lemma for it.
  (rfl)

/-- In `TauCeti.zmodGroupAlgebraModule`, an element of `Δ` acts as in the `R[Δ]`-module
structure. -/
theorem zmodGroupAlgebraModule_of_smul (g : Δ) (x : P) :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    MonoidAlgebra.of (ZMod ℓ) Δ g • x = MonoidAlgebra.of R Δ g • x := by
  simp only [zmodGroupAlgebraModule_smul_def, Representation.asAlgebraHom_of,
    zmodRepresentation_apply]

/-- The scalars of `ZMod ℓ` act on `P` through `TauCeti.zmodGroupAlgebraModule` as through the
given `ZMod ℓ`-module structure. -/
theorem isScalarTower_zmodGroupAlgebraModule :
    letI := zmodGroupAlgebraModule R Δ P ℓ
    IsScalarTower (ZMod ℓ) (ZMod ℓ)[Δ] P :=
  letI := zmodGroupAlgebraModule R Δ P ℓ
  ⟨fun c a x ↦ by simp only [zmodGroupAlgebraModule_smul_def, map_smul, LinearMap.smul_apply]⟩

end ZModGroupAlgebra

end TauCeti
