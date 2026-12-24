/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.RingTheory.Derivation.CyclicVector
public import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Generic solutions of differential modules

Let `B` be a commutative differential ring containing `ℚ`, for instance a differential field of
characteristic zero, and let `(M, D)` be a differential module over `B`
(`TauCeti.IsDifferentialModuleMap B D`). The *generic Taylor map* of `B` is the ring homomorphism

`τ : B → B⟦u⟧`, `τ a = ∑ₙ (∂ⁿ a / n!) uⁿ`,

the expansion of a function around a generic point. Pulling `M` back along `τ` gives a
differential module over `B⟦u⟧`, and a *generic solution* of `M` is a horizontal map from it to
`B⟦u⟧`. By adjunction this is a `τ`-semilinear map `f : M → B⟦u⟧` with `d/du (f m) = f (D m)`,
which is the form used here. `B` acts on the solutions through the constant series, not
through `τ`.

A generic solution is determined by its *initial value* `m ↦ f(m)(0)`, a `B`-linear form on `M`,
and every linear form `l` is the initial value of the formal solution
`m ↦ ∑ₙ (l (Dⁿ m) / n!) uⁿ`. So the formal solutions form a copy of the dual of `M`. Analytic
conditions on the coefficients cut out subspaces: for a `B`-submodule `S` of `B⟦u⟧`, the
solutions with values in `S` form `TauCeti.genericSolutions S D`. Series converging on the open
unit disc and series with bounded coefficients are treated in
`TauCeti.RingTheory.Derivation.GenericSolution.Bounded`.

## Main definitions

* `TauCeti.genericTaylor B`: the generic Taylor map `τ : B →+* B⟦X⟧`.
* `TauCeti.genericSolutions S D`: the generic solutions of `(M, D)` with values in `S`.
* `TauCeti.initialValue`: the constant term of a `τ`-semilinear map, a linear form.
* `TauCeti.IsDifferentialModuleMap.formalSolutionsEquivDual`: the formal solutions are the dual
  of `M`.
* `TauCeti.genericSolutionsComp`: pullback of solutions along a horizontal map.

## Main results

* `TauCeti.coeff_apply_of_mem_genericSolutions`: the `n`-th coefficient of `f m` is
  `f(Dⁿ m)(0) / n!`.
* `TauCeti.finrank_genericSolutions_le`: over a field, the solutions with values in `S` have
  dimension at most `dim_B M`.

## References

* B. Chiarellotto, N. Tsuzuki, *Log-growth filtration and Frobenius slope filtration of
  F-isocrystals at the generic and special points*, Doc. Math. 16 (2011), 33–69.
* N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*,
  [arXiv:1910.03871v3](https://arxiv.org/abs/1910.03871v3), §§3.1–3.3.
-/

public section

open Module PowerSeries
open scoped Differential Nat

namespace TauCeti

variable {B : Type*} [CommRing B] [Algebra ℚ B] [Differential B]

/-! ### The generic Taylor map -/

variable (B) in
/-- The **generic Taylor map** `a ↦ ∑ₙ (∂ⁿ a / n!) Xⁿ` of a differential ring containing `ℚ`. -/
noncomputable def genericTaylor : B →+* B⟦X⟧ :=
  ((Differential.deriv : Derivation ℤ B B).formalTaylor : B →+* B⟦X⟧)

/-- The coefficients of the generic Taylor expansion are the divided derivatives. -/
@[simp]
theorem coeff_genericTaylor (a : B) (n : ℕ) :
    coeff n (genericTaylor B a) = (n ! : ℚ)⁻¹ • (⇑(Differential.deriv : Derivation ℤ B B))^[n] a :=
  Derivation.coeff_formalTaylor _ a n

/-- Multiplying the `n`-th coefficient of the generic Taylor expansion by `n!` gives the `n`-th
derivative. -/
theorem factorial_nsmul_coeff_genericTaylor (a : B) (n : ℕ) :
    n ! • coeff n (genericTaylor B a) = (⇑(Differential.deriv : Derivation ℤ B B))^[n] a := by
  rw [coeff_genericTaylor, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

/-- The generic Taylor expansion of `a` has constant term `a`. -/
@[simp]
theorem constantCoeff_genericTaylor (a : B) : constantCoeff (genericTaylor B a) = a :=
  Derivation.constantCoeff_formalTaylor _ a

/-- The generic Taylor map is horizontal: it intertwines the derivation of `B` with `d/dX`. -/
@[simp]
theorem derivative_genericTaylor (a : B) :
    derivative (genericTaylor B a) = genericTaylor B a′ :=
  Derivation.derivative_formalTaylor _ a

/-! ### Generic solutions -/

variable {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  {S T : Submodule B B⟦X⟧} {D : M →+ M} {E : N →+ N}

variable (S D) in
/-- The **generic solutions** of `(M, D)` with values in a `B`-submodule `S` of `B⟦X⟧`: the maps
`f : M → B⟦X⟧`, semilinear along the generic Taylor map, which take values in `S` and satisfy
`d/dX (f m) = f (D m)`. For `S = ⊤` these are the formal solutions. -/
def genericSolutions : Submodule B (M →ₛₗ[genericTaylor B] B⟦X⟧) where
  carrier := {f | ∀ m, f m ∈ S ∧ derivative (f m) = f (D m)}
  add_mem' hf hg m := ⟨S.add_mem (hf m).1 (hg m).1, by
    rw [LinearMap.add_apply, map_add, (hf m).2, (hg m).2, LinearMap.add_apply]⟩
  zero_mem' m := ⟨S.zero_mem, by simp⟩
  smul_mem' b f hf m := ⟨S.smul_mem b (hf m).1, by
    rw [LinearMap.smul_apply, Derivation.map_smul, (hf m).2, LinearMap.smul_apply]⟩

/-- Membership in the generic solutions, unfolded. -/
theorem mem_genericSolutions {f : M →ₛₗ[genericTaylor B] B⟦X⟧} :
    f ∈ genericSolutions S D ↔ ∀ m, f m ∈ S ∧ derivative (f m) = f (D m) :=
  Iff.rfl

/-- The solutions with values in `S` are the formal solutions with values in `S`. -/
theorem mem_genericSolutions_iff_top {f : M →ₛₗ[genericTaylor B] B⟦X⟧} :
    f ∈ genericSolutions S D ↔ f ∈ genericSolutions ⊤ D ∧ ∀ m, f m ∈ S := by
  simp only [mem_genericSolutions, Submodule.mem_top, true_and, forall_and, and_comm]

/-- Generic solutions are monotone in the space of allowed values. -/
theorem genericSolutions_mono (h : S ≤ T) : genericSolutions S D ≤ genericSolutions T D :=
  fun _ hf m ↦ ⟨h (hf m).1, (hf m).2⟩

/-- The coefficients of the value of a generic solution `f` are the constant terms of its values
at the iterated derivatives: `f m = ∑ₙ (f(Dⁿ m)(0) / n!) Xⁿ`. -/
theorem coeff_apply_of_mem_genericSolutions {f : M →ₛₗ[genericTaylor B] B⟦X⟧}
    (hf : f ∈ genericSolutions S D) (m : M) (n : ℕ) :
    coeff n (f m) = (n ! : ℚ)⁻¹ • constantCoeff (f (D^[n] m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h := congr_arg (coeff n) (hf m).2
    rw [coeff_derivative, ih, ← Function.iterate_succ_apply, mul_comm, ← Nat.cast_succ,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at h
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, ← h, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), one_smul]

/-- Multiplying the `n`-th coefficient of `f m` by `n!` gives the constant term of `f (Dⁿ m)`. -/
theorem factorial_nsmul_coeff_apply_of_mem_genericSolutions {f : M →ₛₗ[genericTaylor B] B⟦X⟧}
    (hf : f ∈ genericSolutions S D) (m : M) (n : ℕ) :
    n ! • coeff n (f m) = constantCoeff (f (D^[n] m)) := by
  rw [coeff_apply_of_mem_genericSolutions hf, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

/-! ### Initial values -/

/-- The **initial value** of a map `f : M → B⟦X⟧` semilinear along the generic Taylor map: the
linear form `m ↦ f(m)(0)`. -/
noncomputable def initialValue : (M →ₛₗ[genericTaylor B] B⟦X⟧) →ₗ[B] Dual B M where
  toFun f :=
    { toFun m := constantCoeff (f m)
      map_add' := by simp
      map_smul' := by simp }
  map_add' f g := by ext; simp
  map_smul' b f := by ext; simp

@[simp]
theorem initialValue_apply (f : M →ₛₗ[genericTaylor B] B⟦X⟧) (m : M) :
    initialValue f m = constantCoeff (f m) :=
  (rfl)

/-- A generic solution is determined by its initial value. -/
theorem eq_of_initialValue_eq {f g : M →ₛₗ[genericTaylor B] B⟦X⟧} (hf : f ∈ genericSolutions S D)
    (hg : g ∈ genericSolutions T D) (h : initialValue f = initialValue g) : f = g := by
  ext m n
  rw [coeff_apply_of_mem_genericSolutions hf, coeff_apply_of_mem_genericSolutions hg,
    ← initialValue_apply, h, initialValue_apply]

/-- Taking initial values is injective on generic solutions. -/
theorem initialValue_domRestrict_injective :
    Function.Injective (initialValue.domRestrict (genericSolutions S D)) :=
  fun f g h ↦ Subtype.ext <| eq_of_initialValue_eq f.property g.property h

namespace IsDifferentialModuleMap

variable (hD : IsDifferentialModuleMap B D)

/-- The **formal solution with initial value `l`**, `m ↦ ∑ₙ (l (Dⁿ m) / n!) Xⁿ`. -/
noncomputable def formalSolution (l : Dual B M) : M →ₛₗ[genericTaylor B] B⟦X⟧ where
  toFun m := PowerSeries.mk fun n ↦ (n ! : ℚ)⁻¹ • l (D^[n] m)
  map_add' m m' := by ext n; simp [iterate_map_add]
  map_smul' a m := by
    -- Both sides satisfy the same first-order recursion, by the Leibniz rule.
    let F (m : M) : B⟦X⟧ := PowerSeries.mk fun n ↦ (n ! : ℚ)⁻¹ • l (D^[n] m)
    have hF (m : M) : derivative (F m) = F (D m) := by
      simp [F]
    have hFadd (m m' : M) : F (m + m') = F m + F m' := by
      ext n; simp [F, iterate_map_add]
    have key (n : ℕ) (a : B) (m : M) :
        coeff n (F (a • m)) = coeff n (genericTaylor B a * F m) := by
      induction n generalizing a m with
      | zero => simp [F]
      | succ n ih =>
        have h : coeff n (derivative (F (a • m))) =
            coeff n (derivative (genericTaylor B a * F m)) := by
          rw [hF, hD.leibniz, hFadd, map_add, ih, ih, Derivation.leibniz, hF,
            derivative_genericTaylor]
          simp only [smul_eq_mul, map_add, mul_comm (F m)]
          ring
        rw [coeff_derivative, coeff_derivative] at h
        have hu : IsUnit ((n : B) + 1) := by
          have := (IsUnit.mk0 ((n : ℚ) + 1) n.cast_add_one_ne_zero).map (algebraMap ℚ B)
          simpa using this
        exact hu.mul_right_cancel h
    ext n
    exact key n a m

/-- The coefficients of the formal solution with initial value `l`. -/
@[simp]
theorem coeff_formalSolution (l : Dual B M) (m : M) (n : ℕ) :
    coeff n (hD.formalSolution l m) = (n ! : ℚ)⁻¹ • l (D^[n] m) := by
  simp [formalSolution]

/-- The formal solution with initial value `l` has constant terms given by `l`. -/
@[simp]
theorem constantCoeff_formalSolution (l : Dual B M) (m : M) :
    constantCoeff (hD.formalSolution l m) = l m := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalSolution]
  simp

/-- The formal solution with initial value `l` has initial value `l`. -/
@[simp]
theorem initialValue_formalSolution (l : Dual B M) : initialValue (hD.formalSolution l) = l := by
  ext m
  simp

/-- The formal solution with a given initial value is a generic solution. -/
theorem formalSolution_mem (l : Dual B M) : hD.formalSolution l ∈ genericSolutions ⊤ D :=
  fun m ↦ ⟨Submodule.mem_top, by
    simp only [formalSolution, LinearMap.coe_mk, AddHom.coe_mk, derivative_mk_inv_factorial_smul,
      Function.iterate_succ_apply]⟩

/-- A generic solution is the formal solution with its own initial value. -/
theorem formalSolution_initialValue {f : M →ₛₗ[genericTaylor B] B⟦X⟧}
    (hf : f ∈ genericSolutions S D) : hD.formalSolution (initialValue f) = f :=
  eq_of_initialValue_eq (hD.formalSolution_mem _) hf (by simp)

/-- **The formal solutions of a differential module are its dual**, through their initial
values. -/
noncomputable def formalSolutionsEquivDual :
    genericSolutions (⊤ : Submodule B B⟦X⟧) D ≃ₗ[B] Dual B M :=
  LinearEquiv.ofBijective (initialValue.domRestrict _)
    ⟨initialValue_domRestrict_injective, fun l ↦
      ⟨⟨hD.formalSolution l, hD.formalSolution_mem l⟩, by simp⟩⟩

@[simp]
theorem formalSolutionsEquivDual_apply (f : genericSolutions (⊤ : Submodule B B⟦X⟧) D) :
    hD.formalSolutionsEquivDual f = initialValue f.val :=
  (rfl)

@[simp]
theorem coe_formalSolutionsEquivDual_symm_apply (l : Dual B M) :
    (hD.formalSolutionsEquivDual.symm l).val = hD.formalSolution l := by
  obtain ⟨f, rfl⟩ := hD.formalSolutionsEquivDual.surjective l
  rw [LinearEquiv.symm_apply_apply, formalSolutionsEquivDual_apply,
    hD.formalSolution_initialValue f.property]

end IsDifferentialModuleMap

/-! ### Functoriality -/

variable (S) in
/-- Pullback of generic solutions along a horizontal map `g : M → N`. -/
noncomputable def genericSolutionsComp (g : M →ₗ[B] N) (hg : ∀ m, g (D m) = E (g m)) :
    genericSolutions S E →ₗ[B] genericSolutions S D where
  toFun f := ⟨f.val.comp g, fun m ↦ ⟨(f.property (g m)).1, by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (f.property (g m)).2, hg]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_genericSolutionsComp_apply (g : M →ₗ[B] N) (hg : ∀ m, g (D m) = E (g m))
    (f : genericSolutions S E) (m : M) :
    (genericSolutionsComp S g hg f).val m = f.val (g m) :=
  (rfl)

/-- Pullback of generic solutions along the identity is the identity. -/
@[simp]
theorem genericSolutionsComp_id :
    genericSolutionsComp (D := D) (E := D) S LinearMap.id (fun _ ↦ rfl) = LinearMap.id := by
  ext f m : 3
  simp

/-- Pullback of generic solutions along a composite is the composite of the pullbacks, in the
opposite order. -/
theorem genericSolutionsComp_comp {P : Type*} [AddCommGroup P] [Module B P] {G : P →+ P}
    (g : M →ₗ[B] N) (hg : ∀ m, g (D m) = E (g m)) (g' : N →ₗ[B] P)
    (hg' : ∀ n, g' (E n) = G (g' n)) :
    genericSolutionsComp S (g' ∘ₗ g) (fun m ↦ by simp [hg, hg']) =
      genericSolutionsComp S g hg ∘ₗ genericSolutionsComp S g' hg' := by
  ext f m : 3
  simp

/-- Pullback of generic solutions along a surjective horizontal map is injective. -/
theorem genericSolutionsComp_injective {g : M →ₗ[B] N} (hg : ∀ m, g (D m) = E (g m))
    (hs : Function.Surjective g) : Function.Injective (genericSolutionsComp S g hg) := by
  refine fun f f' h ↦ Subtype.ext <| LinearMap.ext fun n ↦ ?_
  obtain ⟨m, rfl⟩ := hs n
  simpa using congr_arg (fun k ↦ k.val m) h

/-! ### Dimensions -/

section Field

variable {F V : Type*} [Field F] [Algebra ℚ F] [Differential F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {D : V →+ V}

/-- The generic solutions of a finite-dimensional differential module are finite-dimensional. -/
instance finiteDimensional_genericSolutions (S : Submodule F F⟦X⟧) (D : V →+ V) :
    FiniteDimensional F (genericSolutions S D) :=
  .of_injective _ initialValue_domRestrict_injective

/-- The generic solutions with values in `S` have dimension at most `dim_F V`. -/
theorem finrank_genericSolutions_le (S : Submodule F F⟦X⟧) (D : V →+ V) :
    finrank F (genericSolutions S D) ≤ finrank F V :=
  (LinearMap.finrank_le_finrank_of_injective initialValue_domRestrict_injective).trans_eq
    Subspace.dual_finrank_eq

omit [FiniteDimensional F V] in
/-- The formal solutions have dimension `dim_F V`. -/
theorem IsDifferentialModuleMap.finrank_genericSolutions_top (hD : IsDifferentialModuleMap F D) :
    finrank F (genericSolutions (⊤ : Submodule F F⟦X⟧) D) = finrank F V :=
  hD.formalSolutionsEquivDual.finrank_eq.trans Subspace.dual_finrank_eq

end Field

end TauCeti
