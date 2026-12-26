/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.RingTheory.Node.Bidual
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Vanishing of positive Ext for the section ideal of a pointed node

Let `R = A[Y][X] ⧸ (q(X,Y) - q(s,t))` with `q(X,Y) = X² + γXY + δY²`, over an arbitrary
commutative ring `A`. Write `J = (c,d)` for the section ideal, with `c = u - s` and `d = v - t`,
`D = Hom_R(J,R)` for its dual, `ε` for Knudsen's `sectionDualGenerator`, and `Φ`, `Ψ` for the
node-section matrix and its adjugate.

Throughout this file, `Ext` is `CategoryTheory.Abelian.Ext` in `ModuleCat R`, the Ext-groups
defined by localization at quasi-isomorphisms. Mathlib's derived-functor bifunctor `_root_.Ext`
is not treated here.

By `TauCeti.RingTheory.Node.DualPresentation`, the two ordered presentations `P_J : R² → J`
and `P_D : R² → D` have syzygy modules isomorphic to `D` and `J` respectively:

* `sectionDualSyzygy`, `h ↦ (h(d), h(c))`, embeds `D` onto the kernel of `P_J`, and
  `sectionDualSyzygy ∘ P_D = Ψ`;
* `sectionIdealSyzygy`, `j ↦ (-ε(j), -j)`, embeds `J` onto the kernel of `P_D`, and
  `sectionIdealSyzygy ∘ P_J = Φ`.

So there are short exact sequences `0 → D → R² → J → 0` and `0 → J → R² → D → 0`, which splice
to the two-periodic free resolutions of `J` and `D` by `Φ` and `Ψ`.

For every `A`-module `M`, every `R`-linear map from `D` or from `J` to `N = R ⊗[A] M` extends
along these embeddings (`exists_comp_sectionDualSyzygy_eq`, `exists_comp_sectionIdealSyzygy_eq`).
This follows from the coefficient comparisons `sectionBidualTensorEquiv` and
`sectionDualTensorEquiv`: such a map is a sum of maps `h ↦ h(j) ⊗ m`, respectively
`j ↦ h(j) ⊗ m`, and writing `j` or `h` in terms of the generators gives the extension explicitly.
Extension along the syzygy embeddings is the vanishing of `Ext¹` into `N`, and dimension shifting
along the two short exact sequences then gives vanishing in all positive degrees:

* `subsingleton_ext_sectionIdeal_tensor`, `subsingleton_ext_sectionDual_tensor`:
  `Extⁿ⁺¹_R(J, R ⊗[A] M) = 0` and `Extⁿ⁺¹_R(D, R ⊗[A] M) = 0` for every `A`-module `M`;
* `subsingleton_ext_sectionIdeal`, `subsingleton_ext_sectionDual`: the case `M = A`,
  `Extⁿ⁺¹_R(J, R) = 0` and `Extⁿ⁺¹_R(D, R) = 0`.

Together with biduality, these are the conditions in Ile's definition of a stably reflexive
module, with arbitrary coefficients. No Noetherian, discriminant or nontriviality hypothesis
is needed, and `M` need not be flat.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*,
  arXiv:1106.1588v2, §3, Key Example, Proposition 3.1 and Corollary 3.2.
* R. Ile, *Stably reflexive modules and a lemma of Knudsen*, arXiv:1110.3909v3,
  §3, Definition 3.1, Proposition 3.5 and Remark 3.6.
-/

public section

noncomputable section

namespace TauCeti.PointedNodeRing

open CategoryTheory CategoryTheory.Abelian Matrix TensorProduct

universe u

variable {A : Type u} [CommRing A] (γ δ s t : A)

local notation "R" => PointedNodeRing γ δ s t
local notation "J" => sectionIdeal γ δ s t
local notation "D" => Module.Dual R J

/-! ### Extension of coefficient-valued maps along the syzygy embeddings -/

variable {γ δ s t} in
/-- A coefficient-valued map `h ↦ h(j) ⊗ m` on the dual extends along the syzygy embedding. -/
private theorem exists_comp_sectionDualSyzygy_eq_tensorPairing_tmul {M : Type*}
    [AddCommGroup M] [Module A M] (j : J) (m : M) :
    ∃ ψ : (Fin 2 → R) →ₗ[R] R ⊗[A] M, ψ ∘ₗ sectionDualSyzygy γ δ s t =
      (Module.Dual.eval R J).tensorPairing A M (j ⊗ₜ[A] m) := by
  obtain ⟨z, rfl⟩ := sectionIdealPresentation_surjective γ δ s t j
  refine ⟨LinearMap.smulRight
    (z 0 • LinearMap.proj 1 - z 1 • LinearMap.proj 0 : (Fin 2 → R) →ₗ[R] R) (1 ⊗ₜ[A] m), ?_⟩
  ext h
  rw [LinearMap.tensorPairing_tmul, Module.Dual.eval_apply, sectionIdealPresentation_eq, map_sub,
    map_smul, map_smul]
  simp [smul_tmul']

/-- **Coefficient-valued forms on the dual extend to `R²`.** For every `A`-module `M`, every
`R`-linear map `D → R ⊗[A] M` factors through the syzygy embedding `h ↦ (h(d), h(c))`. -/
theorem exists_comp_sectionDualSyzygy_eq (M : Type*) [AddCommGroup M] [Module A M]
    (φ : D →ₗ[R] R ⊗[A] M) :
    ∃ ψ : (Fin 2 → R) →ₗ[R] R ⊗[A] M, ψ ∘ₗ sectionDualSyzygy γ δ s t = φ := by
  rw [← tensorPairing_sectionBidualTensorEquiv_symm γ δ s t M φ]
  induction (sectionBidualTensorEquiv γ δ s t M).symm φ with
  | tmul j m => exact exists_comp_sectionDualSyzygy_eq_tensorPairing_tmul j m
  | add x y hx hy =>
    obtain ⟨ψ₁, h₁⟩ := hx
    obtain ⟨ψ₂, h₂⟩ := hy
    exact ⟨ψ₁ + ψ₂, by rw [LinearMap.add_comp, h₁, h₂, map_add]⟩

variable {γ δ s t} in
/-- A coefficient-valued map `j ↦ h(j) ⊗ m` on the ideal extends along the syzygy embedding. -/
private theorem exists_comp_sectionIdealSyzygy_eq_tensorPairing_tmul {M : Type*}
    [AddCommGroup M] [Module A M] (h : D) (m : M) :
    ∃ ψ : (Fin 2 → R) →ₗ[R] R ⊗[A] M, ψ ∘ₗ sectionIdealSyzygy γ δ s t =
      (LinearMap.id : D →ₗ[R] D).tensorPairing A M (h ⊗ₜ[A] m) := by
  obtain ⟨z, rfl⟩ := sectionDualPresentation_surjective γ δ s t h
  refine ⟨LinearMap.smulRight
    (z 1 • LinearMap.proj 0 - z 0 • LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R) (1 ⊗ₜ[A] m), ?_⟩
  ext j
  simp only [LinearMap.comp_apply, sectionIdealSyzygy_apply, LinearMap.smulRight_apply,
    LinearMap.tensorPairing_tmul, LinearMap.id_apply, sectionDualPresentation_apply]
  simp [smul_tmul', sub_eq_add_neg, add_comm]

/-- **Coefficient-valued forms on the section ideal extend to `R²`.** For every `A`-module `M`,
every `R`-linear map `J → R ⊗[A] M` factors through the syzygy embedding `j ↦ (-ε(j), -j)`. -/
theorem exists_comp_sectionIdealSyzygy_eq (M : Type*) [AddCommGroup M] [Module A M]
    (φ : J →ₗ[R] R ⊗[A] M) :
    ∃ ψ : (Fin 2 → R) →ₗ[R] R ⊗[A] M, ψ ∘ₗ sectionIdealSyzygy γ δ s t = φ := by
  rw [← tensorPairing_sectionDualTensorEquiv_symm γ δ s t M φ]
  induction (sectionDualTensorEquiv γ δ s t M).symm φ with
  | tmul h m => exact exists_comp_sectionIdealSyzygy_eq_tensorPairing_tmul h m
  | add x y hx hy =>
    obtain ⟨ψ₁, h₁⟩ := hx
    obtain ⟨ψ₂, h₂⟩ := hy
    exact ⟨ψ₁ + ψ₂, by rw [LinearMap.add_comp, h₁, h₂, map_add]⟩

/-! ### Vanishing of positive Ext -/

/-- The short exact sequence `0 → D → R² → J → 0`. -/
private abbrev sectionIdealShortComplex : ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero (sectionDualSyzygy γ δ s t)
    (sectionIdealPresentation γ δ s t)
    (exact_sectionDualSyzygy_sectionIdealPresentation γ δ s t).linearMap_comp_eq_zero

private theorem shortExact_sectionIdealShortComplex :
    (sectionIdealShortComplex γ δ s t).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_sectionDualSyzygy_sectionIdealPresentation γ δ s t)
    (sectionDualSyzygy_injective γ δ s t) (sectionIdealPresentation_surjective γ δ s t)

/-- The short exact sequence `0 → J → R² → D → 0`. -/
private abbrev sectionDualShortComplex : ShortComplex (ModuleCat.{u} R) :=
  ModuleCat.shortComplexOfCompEqZero (sectionIdealSyzygy γ δ s t)
    (sectionDualPresentation γ δ s t)
    (exact_sectionIdealSyzygy_sectionDualPresentation γ δ s t).linearMap_comp_eq_zero

private theorem shortExact_sectionDualShortComplex :
    (sectionDualShortComplex γ δ s t).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_sectionIdealSyzygy_sectionDualPresentation γ δ s t)
    (sectionIdealSyzygy_injective γ δ s t) (sectionDualPresentation_surjective γ δ s t)

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- Simultaneous dimension shifting along the two syzygy sequences: in each positive degree,
both `Ext(J, R ⊗[A] M)` and `Ext(D, R ⊗[A] M)` vanish. -/
private theorem ext_eq_zero_and_ext_eq_zero (n : ℕ) :
    (∀ x : Ext.{u} (ModuleCat.of R J) (ModuleCat.of R (R ⊗[A] M)) (n + 1), x = 0) ∧
      ∀ x : Ext.{u} (ModuleCat.of R D) (ModuleCat.of R (R ⊗[A] M)) (n + 1), x = 0 := by
  induction n with
  | zero =>
    exact ⟨(shortExact_sectionIdealShortComplex γ δ s t).moduleCat_ext_eq_zero_of_exists_comp_eq
      (exists_comp_sectionDualSyzygy_eq γ δ s t M),
      (shortExact_sectionDualShortComplex γ δ s t).moduleCat_ext_eq_zero_of_exists_comp_eq
      (exists_comp_sectionIdealSyzygy_eq γ δ s t M)⟩
  | succ n ih =>
    exact ⟨(shortExact_sectionIdealShortComplex γ δ s t).ext_X₃_eq_zero_of_ext_X₁_eq_zero ih.2,
      (shortExact_sectionDualShortComplex γ δ s t).ext_X₃_eq_zero_of_ext_X₁_eq_zero ih.1⟩

/-- **Positive Ext of the section ideal with arbitrary coefficients vanishes**:
`Extⁿ⁺¹_R(J, R ⊗[A] M) = 0` for every `A`-module `M`, flat or not, where `Ext` is
`CategoryTheory.Abelian.Ext`. -/
theorem subsingleton_ext_sectionIdeal_tensor (n : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of R J) (ModuleCat.of R (R ⊗[A] M)) (n + 1)) :=
  ⟨fun x y ↦ by rw [(ext_eq_zero_and_ext_eq_zero γ δ s t M n).1 x,
    (ext_eq_zero_and_ext_eq_zero γ δ s t M n).1 y]⟩

/-- **Positive Ext of the section dual with arbitrary coefficients vanishes**:
`Extⁿ⁺¹_R(Hom_R(J,R), R ⊗[A] M) = 0` for every `A`-module `M`, flat or not, where `Ext` is
`CategoryTheory.Abelian.Ext`. -/
theorem subsingleton_ext_sectionDual_tensor (n : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of R D) (ModuleCat.of R (R ⊗[A] M)) (n + 1)) :=
  ⟨fun x y ↦ by rw [(ext_eq_zero_and_ext_eq_zero γ δ s t M n).2 x,
    (ext_eq_zero_and_ext_eq_zero γ δ s t M n).2 y]⟩

omit M in
/-- **Positive Ext of the section ideal into the ring vanishes**: `Extⁿ⁺¹_R(J, R) = 0`,
where `Ext` is `CategoryTheory.Abelian.Ext`. -/
theorem subsingleton_ext_sectionIdeal (n : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of R J) (ModuleCat.of R R) (n + 1)) :=
  have := subsingleton_ext_sectionIdeal_tensor γ δ s t A n
  (extAddEquivOfIso (Iso.refl _) (AlgebraTensorModule.rid A R R).toModuleIso
    (n + 1)).symm.injective.subsingleton

omit M in
/-- **Positive Ext of the section dual into the ring vanishes**:
`Extⁿ⁺¹_R(Hom_R(J,R), R) = 0`, where `Ext` is `CategoryTheory.Abelian.Ext`. -/
theorem subsingleton_ext_sectionDual (n : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of R D) (ModuleCat.of R R) (n + 1)) :=
  have := subsingleton_ext_sectionDual_tensor γ δ s t A n
  (extAddEquivOfIso (Iso.refl _) (AlgebraTensorModule.rid A R R).toModuleIso
    (n + 1)).symm.injective.subsingleton

end TauCeti.PointedNodeRing
