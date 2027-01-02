/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AutomorphyFactor
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Fin.Add.Basic

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-!
# Slash actions at several places: tensor products of automorphy factors

Let `A` be a restricted automorphy factor for a monoid `M` on the unit Tate algebra
`R⟨z₁, …, zₖ⟩` and `B` one for a monoid `N` on `R⟨w₁, …, wₘ⟩`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor`). For the coefficient modules of
overconvergent automorphic forms attached to a finite set of places, `A` and `B` are the analytic
weights at two places `v ≠ v'`, with `M` and `N` the monoids `Σ₀(ϖ_vᵗ)` and `Σ₀(ϖ_{v'}ᵗ')`, and the
coefficient module at both places is the completed tensor product `R⟨z⟩ ⊗̂_R R⟨w⟩` with the
product monoid `M × N` acting factorwise.

This file works throughout in the `c₀` model of that completed tensor product: the unit Tate
algebra `R⟨z₁, …, zₖ, w₁, …, wₘ⟩` in the union of the variables, with `f ⊗ g` represented by the
product `f(z) · g(w)` of a series in the first `k` variables and a series in the last `m`
(`TauCeti.MvPowerSeries.restrictedFinAddFirstBlockAlgHom`,
`TauCeti.MvPowerSeries.restrictedFinAddLastBlockAlgHom`). What is proved here about this model is
that these products determine continuous additive maps out of it
(`TauCeti.MvPowerSeries.restrictedFinAdd_ext_of_continuous`). No comparison with the abstract
completed tensor product `TauCeti.Huber.BanachModule.CompletedTensor` is proved in this file, so
every statement below is about `R⟨z, w⟩` and the products `f(z) · g(w)` only.

The **tensor product** `A.tprod B` is the automorphy factor for `M × N` on `R⟨z, w⟩` with
substitution `(w_{A,γ}(z), w_{B,δ}(w))` and factor `j_A(γ)(z) · j_B(δ)(w)` at `(γ, δ)`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.tprod`). Its slash operators act factorwise on
pure tensors,

`(f(z) · g(w)) | (γ, δ) = (f |_A γ)(z) · (g |_B δ)(w)`

(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.tprod_slash_mul`), and they are the only
continuous additive operators doing so
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.eq_tprod_slash`), so in the `c₀` model the
slash action of `M × N` is determined by the two slash actions. Reordering the tensor factors
intertwines the actions: renaming the variables along `finAddFlip` carries the slash action of
`A.tprod B` at `(γ, δ)` to that of `B.tprod A` at `(δ, γ)`
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finAddFlip_tprod_slash`).
Iterating the construction gives the action of a product of monoids indexed by a finite set of
places, one block of variables for each place; reassociating the variables intertwines the two
ways of bracketing three factors
(`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finCongr_add_assoc_tprod_slash`),
so the result does not depend on the bracketing.

## Main definitions

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.tprod`: the tensor product of restricted
  automorphy factors for `M` and `N`, an automorphy factor for `M × N` in the union of the
  variables.

## Main results

* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.tprod_slash_mul`: the slash operators act
  factorwise on pure tensors.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.eq_tprod_slash`: they are the only continuous
  additive operators doing so.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.norm_tprod_slash_apply_le`: the slash by
  `(γ, δ)` is bounded by the product of the norms of the two factors.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finAddFlip_mul`,
  `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finAddFlip_tprod_slash`:
  exchanging the blocks of variables swaps the factors of a pure tensor and intertwines the slash
  actions of `A.tprod B` and `B.tprod A`.
* `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finCongr_add_assoc_mul`,
  `TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.renameAlgEquiv_finCongr_add_assoc_tprod_slash`:
  reassociating the variables reassociates pure tensors and intertwines the slash actions of
  `(A.tprod B).tprod C` and `A.tprod (B.tprod C)`.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320 (2007), 59–120, §10.
* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, Grundlehren 261, §§2.1.7,
  5.1.
-/

public section

open MvPowerSeries MulOpposite

namespace TauCeti.MvPowerSeries

namespace RestrictedAutomorphyFactor

variable {M N R : Type*} [Monoid M] [Monoid N] [NormedCommRing R] [IsUltrametricDist R]
  [CompleteSpace R] {k m : ℕ}
  (A : RestrictedAutomorphyFactor M R k) (B : RestrictedAutomorphyFactor N R m)

/-- The inclusion of the first block of variables at unit radii. -/
local notation "ι₁" =>
  restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (k + m) ↦ (1 : ℝ)) (m := m)

/-- The inclusion of the last block of variables at unit radii. -/
local notation "ι₂" =>
  restrictedFinAddLastBlockAlgHom (R := R) (r := fun _ : Fin (k + m) ↦ (1 : ℝ)) (k := k)

omit [CompleteSpace R] in
/-- Continuous algebra homomorphisms between unit Tate algebras agreeing on the variables are
equal. -/
private theorem unitAlgHom_ext {a b : ℕ}
    {ψ₁ ψ₂ : (IsRestricted.subring (R := R) fun _ : Fin a ↦ (1 : ℝ)) →ₐ[R]
      IsRestricted.subring (R := R) fun _ : Fin b ↦ (1 : ℝ)}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂)
    (hX : ∀ i, ψ₁ ⟨X i, isRestricted_X _ i⟩ = ψ₂ ⟨X i, isRestricted_X _ i⟩) : ψ₁ = ψ₂ :=
  AlgHom.toRingHom_injective <| isRestricted_subring_ringHom_ext_of_continuous h₁ h₂
    (fun a ↦ by simp) hX

/-- The substitution of the tensor product at `γ`: the substitution of `A` at `γ.1` in the first
block of variables and that of `B` at `γ.2` in the last block. -/
private noncomputable def tprodSubst (γ : M × N) :
    Fin (k + m) → IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ) :=
  Fin.append (fun i ↦ ι₁ (A.subst γ.1 i)) fun j ↦ ι₂ (B.subst γ.2 j)

private theorem norm_tprodSubst_le (γ : M × N) (l : Fin (k + m)) : ‖tprodSubst A B γ l‖ ≤ 1 :=
  Fin.addCases (fun i ↦ by simpa [tprodSubst] using A.norm_subst_le γ.1 i)
    (fun j ↦ by simpa [tprodSubst] using B.norm_subst_le γ.2 j) l

/-- Substituting the substitution of the tensor product into the first block of variables. -/
private theorem restrictedAnalyticSubst_tprodSubst_first (γ : M × N)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    restrictedAnalyticSubst (tprodSubst A B γ) (norm_tprodSubst_le A B γ) (ι₁ f) =
      ι₁ (restrictedAnalyticSubst (A.subst γ.1) (A.norm_subst_le γ.1) f) := by
  rw [restrictedAnalyticSubst_restrictedFinAddFirstBlockAlgHom,
    restrictedFinAddFirstBlockAlgHom_restrictedAnalyticSubst]
  exact restrictedAnalyticSubst_congr (funext fun i ↦ Fin.append_left _ _ i) f

/-- Substituting the substitution of the tensor product into the last block of variables. -/
private theorem restrictedAnalyticSubst_tprodSubst_last (γ : M × N)
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ)) :
    restrictedAnalyticSubst (tprodSubst A B γ) (norm_tprodSubst_le A B γ) (ι₂ g) =
      ι₂ (restrictedAnalyticSubst (B.subst γ.2) (B.norm_subst_le γ.2) g) := by
  rw [restrictedAnalyticSubst_restrictedFinAddLastBlockAlgHom,
    restrictedFinAddLastBlockAlgHom_restrictedAnalyticSubst]
  exact restrictedAnalyticSubst_congr (funext fun j ↦ Fin.append_right _ _ j) g

private theorem tprodSubst_one (l : Fin (k + m)) :
    tprodSubst A B 1 l = ⟨X l, isRestricted_monomial _ (Finsupp.single l 1) 1⟩ :=
  Fin.addCases (fun i ↦ by simp [tprodSubst, A.subst_one])
    (fun j ↦ by simp [tprodSubst, B.subst_one]) l

private theorem tprodSubst_mul (γ δ : M × N) (l : Fin (k + m)) :
    tprodSubst A B (γ * δ) l =
      restrictedAnalyticSubst (tprodSubst A B δ) (norm_tprodSubst_le A B δ)
        (tprodSubst A B γ l) :=
  Fin.addCases (fun i ↦ by
      simp only [tprodSubst, Fin.append_left, Prod.fst_mul, A.subst_mul]
      exact (restrictedAnalyticSubst_tprodSubst_first A B δ _).symm)
    (fun j ↦ by
      simp only [tprodSubst, Fin.append_right, Prod.snd_mul, B.subst_mul]
      exact (restrictedAnalyticSubst_tprodSubst_last A B δ _).symm) l

private theorem tprodFactor_mul (γ δ : M × N) :
    ι₁ (A.factor (γ * δ).1) * ι₂ (B.factor (γ * δ).2) =
      restrictedAnalyticSubst (tprodSubst A B δ) (norm_tprodSubst_le A B δ)
          (ι₁ (A.factor γ.1) * ι₂ (B.factor γ.2)) *
        (ι₁ (A.factor δ.1) * ι₂ (B.factor δ.2)) := by
  simp only [Prod.fst_mul, Prod.snd_mul, A.factor_mul, B.factor_mul, map_mul,
    restrictedAnalyticSubst_tprodSubst_first, restrictedAnalyticSubst_tprodSubst_last]
  ring

/-- The **tensor product** of restricted automorphy factors `A` for `M` in `k` variables and `B`
for `N` in `m` variables: the automorphy factor for `M × N` in `k + m` variables whose
substitution at `(γ, δ)` is that of `A` at `γ` in the first `k` variables and that of `B` at `δ`
in the last `m`, and whose factor is `j_A(γ)(z) · j_B(δ)(w)`. It acts factorwise on the products
`f(z) · g(w)` in `R⟨z, w⟩`, which this file uses as the `c₀` model of `R⟨z⟩ ⊗̂_R R⟨w⟩`. -/
noncomputable def tprod : RestrictedAutomorphyFactor (M × N) R (k + m) where
  subst := tprodSubst A B
  norm_subst_le := norm_tprodSubst_le A B
  factor γ := ι₁ (A.factor γ.1) * ι₂ (B.factor γ.2)
  subst_one := tprodSubst_one A B
  subst_mul := tprodSubst_mul A B
  factor_one := by simp [A.factor_one, B.factor_one]
  factor_mul := tprodFactor_mul A B

/-- The substitution of the tensor product in the first block of variables is the substitution of
the first factor. -/
@[simp]
theorem tprod_subst_castAdd (γ : M × N) (i : Fin k) :
    (A.tprod B).subst γ (Fin.castAdd m i) = ι₁ (A.subst γ.1 i) := by
  simp [tprod, tprodSubst]

/-- The substitution of the tensor product in the last block of variables is the substitution of
the second factor. -/
@[simp]
theorem tprod_subst_natAdd (γ : M × N) (j : Fin m) :
    (A.tprod B).subst γ (Fin.natAdd k j) = ι₂ (B.subst γ.2 j) := by
  simp [tprod, tprodSubst]

/-- The factor of the tensor product is the product of the two factors, each in its own block of
variables. -/
@[simp]
theorem tprod_factor (γ : M × N) :
    (A.tprod B).factor γ = ι₁ (A.factor γ.1) * ι₂ (B.factor γ.2) :=
  (rfl)

/-- Substituting the substitution of the tensor product is substituting `tprodSubst`, of which it
is the definition. -/
private theorem restrictedAnalyticSubst_tprod_subst (γ : M × N)
    (x : IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) :
    restrictedAnalyticSubst ((A.tprod B).subst γ) ((A.tprod B).norm_subst_le γ) x =
      restrictedAnalyticSubst (tprodSubst A B γ) (norm_tprodSubst_le A B γ) x :=
  (rfl)

variable [NormOneClass R]

/-- **The slash action of a tensor product on pure tensors**:
`(f(z) · g(w)) | (γ, δ) = (f |_A γ)(z) · (g |_B δ)(w)`. -/
theorem tprod_slash_mul (γ : M × N) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ)) :
    (A.tprod B).slash (op γ) (ι₁ f * ι₂ g) = ι₁ (A.slash (op γ.1) f) * ι₂ (B.slash (op γ.2) g) := by
  simp only [slash_apply, tprod_factor, map_mul, restrictedAnalyticSubst_tprod_subst,
    restrictedAnalyticSubst_tprodSubst_first, restrictedAnalyticSubst_tprodSubst_last]
  ring

/-- **The slash action of a tensor product is determined by the two slash actions**: a continuous
additive operator on `R⟨z, w⟩` acting on every product of the two blocks as
`f(z) · g(w) ↦ (f |_A γ)(z) · (g |_B δ)(w)` is the slash operator of `A.tprod B` at `(γ, δ)`. -/
theorem eq_tprod_slash {F : Type*}
    [FunLike F (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ))
      (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ))]
    [AddMonoidHomClass F (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ))
      (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ))]
    {T : F} (hT : Continuous T) (γ : M × N)
    (h : ∀ (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
      (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ)),
      T (ι₁ f * ι₂ g) = ι₁ (A.slash (op γ.1) f) * ι₂ (B.slash (op γ.2) g))
    (x : IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) :
    T x = (A.tprod B).slash (op γ) x :=
  DFunLike.congr_fun (restrictedFinAdd_ext_of_continuous (φ := AddMonoidHom.ofClass T)
    (ψ := ((A.tprod B).slash (op γ)).toLinearMap.toAddMonoidHom) hT
    ((A.tprod B).slash (op γ)).continuous
    fun f g ↦ (h f g).trans (A.tprod_slash_mul B γ f g).symm) x

omit [NormOneClass R] in
/-- The factor of the tensor product is bounded by the product of the norms of the two factors. -/
theorem norm_tprod_factor_le (γ : M × N) :
    ‖(A.tprod B).factor γ‖ ≤ ‖A.factor γ.1‖ * ‖B.factor γ.2‖ := by
  rw [tprod_factor]
  refine (norm_mul_le _ _).trans_eq ?_
  rw [norm_restrictedFinAddFirstBlockAlgHom, norm_restrictedFinAddLastBlockAlgHom]

/-- The slash operator of the tensor product at `(γ, δ)` is bounded by the product of the norms of
the factors of `A` at `γ` and of `B` at `δ`; it is a contraction when both factors have norm at
most one. -/
theorem norm_tprod_slash_apply_le (γ : M × N)
    (x : IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) :
    ‖(A.tprod B).slash (op γ) x‖ ≤ ‖A.factor γ.1‖ * ‖B.factor γ.2‖ * ‖x‖ :=
  ((A.tprod B).norm_slash_apply_le γ x).trans
    (mul_le_mul_of_nonneg_right (A.norm_tprod_factor_le B γ) (norm_nonneg x))

/-! ### Reordering the tensor factors -/

/-- Renaming the variables along `finAddFlip`, which exchanges the first `k` variables with the last
`m`, as an isometric algebra isomorphism `R⟨z, w⟩ ≃ R⟨w, z⟩` of unit Tate algebras. -/
local notation "flip" => IsRestricted.renameAlgEquiv (R := R) (finAddFlip (m := k) (n := m))
  fun _ ↦ (1 : ℝ)

omit [NormOneClass R] [CompleteSpace R] in
/-- **Exchanging the two blocks of variables swaps the factors of a pure tensor**:
`f(z) · g(w) ↦ g(w) · f(z)`. -/
theorem renameAlgEquiv_finAddFlip_mul (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ)) :
    flip (ι₁ f * ι₂ g) =
      restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (m + k) ↦ (1 : ℝ)) (m := k) g *
        restrictedFinAddLastBlockAlgHom (R := R) (r := fun _ : Fin (m + k) ↦ (1 : ℝ)) (k := m)
          f := by
  have hflip : Continuous (flip) :=
    (AddMonoidHomClass.isometry_iff_norm _ |>.mpr (IsRestricted.norm_renameAlgEquiv _ _)).continuous
  -- both sides are continuous algebra homomorphisms determined by the images of the variables
  have h₁ : (flip).toAlgHom.comp ι₁ = restrictedFinAddLastBlockAlgHom (R := R)
      (r := fun _ : Fin (m + k) ↦ (1 : ℝ)) (k := m) := by
    refine unitAlgHom_ext (hflip.comp isometry_restrictedFinAddFirstBlockAlgHom.continuous)
      isometry_restrictedFinAddLastBlockAlgHom.continuous fun i ↦ ?_
    rw [AlgHom.comp_apply, restrictedFinAddFirstBlockAlgHom_X, AlgEquiv.toAlgHom_apply,
      IsRestricted.renameAlgEquiv_X, restrictedFinAddLastBlockAlgHom_X]
    congr 2
    simp
  have h₂ : (flip).toAlgHom.comp ι₂ = restrictedFinAddFirstBlockAlgHom (R := R)
      (r := fun _ : Fin (m + k) ↦ (1 : ℝ)) (m := k) := by
    refine unitAlgHom_ext (hflip.comp isometry_restrictedFinAddLastBlockAlgHom.continuous)
      isometry_restrictedFinAddFirstBlockAlgHom.continuous fun j ↦ ?_
    rw [AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X, AlgEquiv.toAlgHom_apply,
      IsRestricted.renameAlgEquiv_X, restrictedFinAddFirstBlockAlgHom_X]
    congr 2
    simp
  rw [map_mul, mul_comm, ← DFunLike.congr_fun h₁ f, ← DFunLike.congr_fun h₂ g]
  rfl

/-- **Reordering the tensor factors intertwines the slash actions**: renaming the variables along
`finAddFlip` carries the slash operator of `A.tprod B` at `(γ, δ)` to that of `B.tprod A` at
`(δ, γ)`. -/
theorem renameAlgEquiv_finAddFlip_tprod_slash (γ : M × N)
    (x : IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) :
    flip ((A.tprod B).slash (op γ) x) = (B.tprod A).slash (op γ.swap) (flip x) := by
  have hflip : Continuous (flip) :=
    (AddMonoidHomClass.isometry_iff_norm _ |>.mpr (IsRestricted.norm_renameAlgEquiv _ _)).continuous
  let φ : (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) →+
      IsRestricted.subring (R := R) fun _ : Fin (m + k) ↦ (1 : ℝ) :=
    (AddMonoidHom.ofClass flip).comp
      ((A.tprod B).slash (op γ)).toLinearMap.toAddMonoidHom
  let ψ : (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) →+
      IsRestricted.subring (R := R) fun _ : Fin (m + k) ↦ (1 : ℝ) :=
    ((B.tprod A).slash (op γ.swap)).toLinearMap.toAddMonoidHom.comp
      (AddMonoidHom.ofClass flip)
  refine DFunLike.congr_fun (restrictedFinAdd_ext_of_continuous (φ := φ) (ψ := ψ)
    (hflip.comp ((A.tprod B).slash (op γ)).continuous)
    (((B.tprod A).slash (op γ.swap)).continuous.comp hflip) fun f g ↦ ?_) x
  simp only [φ, ψ, AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe,
    ContinuousLinearMap.coe_coe, Function.comp_apply]
  rw [tprod_slash_mul, renameAlgEquiv_finAddFlip_mul, renameAlgEquiv_finAddFlip_mul,
    tprod_slash_mul]
  rfl

/-! ### Associativity -/

section Assoc

variable {P : Type*} [Monoid P] {n : ℕ} (C : RestrictedAutomorphyFactor P R n)

/-- The inclusion of the first `a` of `a + b` variables at unit radii. -/
local notation "ι₁[" a ", " b "]" =>
  restrictedFinAddFirstBlockAlgHom (R := R) (r := fun _ : Fin (a + b) ↦ (1 : ℝ)) (m := b)

/-- The inclusion of the last `b` of `a + b` variables at unit radii. -/
local notation "ι₂[" a ", " b "]" =>
  restrictedFinAddLastBlockAlgHom (R := R) (r := fun _ : Fin (a + b) ↦ (1 : ℝ)) (k := a)

/-- Reassociating the variables, `Fin (k + m + n) ≃ Fin (k + (m + n))`, as an isometric algebra
isomorphism of unit Tate algebras. -/
local notation "assoc" =>
  IsRestricted.renameAlgEquiv (R := R) (finCongr (Nat.add_assoc k m n)) fun _ ↦ (1 : ℝ)

omit [NormOneClass R] [CompleteSpace R] in
private theorem continuous_assoc : Continuous (assoc) :=
  (AddMonoidHomClass.isometry_iff_norm _ |>.mpr (IsRestricted.norm_renameAlgEquiv _ _)).continuous

omit [NormOneClass R] [CompleteSpace R] in
/-- **Reassociating the variables reassociates a pure tensor**:
`(f(x) · g(y)) · h(z) ↦ f(x) · (g(y) · h(z))`. -/
theorem renameAlgEquiv_finCongr_add_assoc_mul
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ))
    (g : IsRestricted.subring (R := R) fun _ : Fin m ↦ (1 : ℝ))
    (h : IsRestricted.subring (R := R) fun _ : Fin n ↦ (1 : ℝ)) :
    assoc (ι₁[k + m, n] (ι₁[k, m] f * ι₂[k, m] g) * ι₂[k + m, n] h) =
      ι₁[k, m + n] f * ι₂[k, m + n] (ι₁[m, n] g * ι₂[m, n] h) := by
  -- each side is a continuous algebra homomorphism determined by the images of the variables
  have c₁ : Continuous (ι₁[k + m, n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₂ : Continuous (ι₂[k + m, n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₃ : Continuous (ι₁[k, m]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₄ : Continuous (ι₂[k, m]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₅ : Continuous (ι₁[m, n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₆ : Continuous (ι₂[m, n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have c₇ : Continuous (ι₁[k, m + n]) := isometry_restrictedFinAddFirstBlockAlgHom.continuous
  have c₈ : Continuous (ι₂[k, m + n]) := isometry_restrictedFinAddLastBlockAlgHom.continuous
  have e₁ : (assoc).toAlgHom.comp (ι₁[k + m, n].comp ι₁[k, m]) = ι₁[k, m + n] := by
    refine unitAlgHom_ext (continuous_assoc.comp (c₁.comp c₃)) c₇ fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddFirstBlockAlgHom_X,
      restrictedFinAddFirstBlockAlgHom_X, restrictedFinAddFirstBlockAlgHom_X,
      AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    congr 2
  have e₂ : (assoc).toAlgHom.comp (ι₁[k + m, n].comp ι₂[k, m]) = ι₂[k, m + n].comp ι₁[m, n] := by
    refine unitAlgHom_ext (continuous_assoc.comp (c₁.comp c₄)) (c₈.comp c₅) fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X,
      restrictedFinAddFirstBlockAlgHom_X, restrictedFinAddFirstBlockAlgHom_X,
      restrictedFinAddLastBlockAlgHom_X, AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    congr 2
  have e₃ : (assoc).toAlgHom.comp ι₂[k + m, n] = ι₂[k, m + n].comp ι₂[m, n] := by
    refine unitAlgHom_ext (continuous_assoc.comp c₂) (c₈.comp c₆) fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictedFinAddLastBlockAlgHom_X,
      restrictedFinAddLastBlockAlgHom_X, restrictedFinAddLastBlockAlgHom_X,
      AlgEquiv.toAlgHom_apply, IsRestricted.renameAlgEquiv_X]
    congr 2
    exact Fin.ext (by simp [Nat.add_assoc])
  have e₁' : assoc (ι₁[k + m, n] (ι₁[k, m] f)) = ι₁[k, m + n] f := DFunLike.congr_fun e₁ f
  have e₂' : assoc (ι₁[k + m, n] (ι₂[k, m] g)) = ι₂[k, m + n] (ι₁[m, n] g) :=
    DFunLike.congr_fun e₂ g
  have e₃' : assoc (ι₂[k + m, n] h) = ι₂[k, m + n] (ι₂[m, n] h) := DFunLike.congr_fun e₃ h
  rw [map_mul, map_mul, map_mul, map_mul (ι₂[k, m + n]), e₁', e₂', e₃', mul_assoc]

/-- **Reassociating the tensor factors intertwines the slash actions**: reassociating the
variables carries the slash operator of `(A.tprod B).tprod C` at `((γ, δ), ε)` to that of
`A.tprod (B.tprod C)` at `(γ, (δ, ε))`. -/
theorem renameAlgEquiv_finCongr_add_assoc_tprod_slash (γ : (M × N) × P)
    (x : IsRestricted.subring (R := R) fun _ : Fin (k + m + n) ↦ (1 : ℝ)) :
    assoc (((A.tprod B).tprod C).slash (op γ) x) =
      (A.tprod (B.tprod C)).slash (op (MulEquiv.prodAssoc γ)) (assoc x) := by
  let φ : (IsRestricted.subring (R := R) fun _ : Fin (k + m + n) ↦ (1 : ℝ)) →+
      IsRestricted.subring (R := R) fun _ : Fin (k + (m + n)) ↦ (1 : ℝ) :=
    (AddMonoidHom.ofClass assoc).comp
      (((A.tprod B).tprod C).slash (op γ)).toLinearMap.toAddMonoidHom
  let ψ : (IsRestricted.subring (R := R) fun _ : Fin (k + m + n) ↦ (1 : ℝ)) →+
      IsRestricted.subring (R := R) fun _ : Fin (k + (m + n)) ↦ (1 : ℝ) :=
    ((A.tprod (B.tprod C)).slash (op (MulEquiv.prodAssoc γ))).toLinearMap.toAddMonoidHom.comp
      (AddMonoidHom.ofClass assoc)
  have hφ : Continuous φ :=
    continuous_assoc.comp (((A.tprod B).tprod C).slash (op γ)).continuous
  have hψ : Continuous ψ :=
    ((A.tprod (B.tprod C)).slash (op (MulEquiv.prodAssoc γ))).continuous.comp continuous_assoc
  -- split off the last factor, then split the first `k + m` variables
  refine DFunLike.congr_fun (restrictedFinAdd_ext_of_continuous hφ hψ fun y h ↦ ?_) x
  let μ : (IsRestricted.subring (R := R) fun _ : Fin (k + m) ↦ (1 : ℝ)) →+
      IsRestricted.subring (R := R) fun _ : Fin (k + m + n) ↦ (1 : ℝ) :=
    (AddMonoidHom.mulRight (ι₂[k + m, n] h)).comp (AddMonoidHom.ofClass ι₁[k + m, n])
  have hμ : Continuous μ :=
    (continuous_mul_const _).comp isometry_restrictedFinAddFirstBlockAlgHom.continuous
  refine DFunLike.congr_fun (restrictedFinAdd_ext_of_continuous (φ := φ.comp μ) (ψ := ψ.comp μ)
    (hφ.comp hμ) (hψ.comp hμ) fun f g ↦ ?_) y
  simp only [φ, ψ, μ, AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass, AddMonoidHom.coe_mulRight,
    LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe, Function.comp_apply]
  rw [tprod_slash_mul, tprod_slash_mul, renameAlgEquiv_finCongr_add_assoc_mul,
    renameAlgEquiv_finCongr_add_assoc_mul, tprod_slash_mul, tprod_slash_mul]
  rfl

end Assoc

end RestrictedAutomorphyFactor

end TauCeti.MvPowerSeries
