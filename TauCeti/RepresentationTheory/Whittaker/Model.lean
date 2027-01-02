/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
public import TauCeti.RepresentationTheory.Coinduced.Reciprocity
public import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Whittaker functionals and Whittaker models of `GLₙ`

Let `N` be the group of upper unitriangular matrices in `GLₙ₊₁(R)` and let `ψ` be an additive
character of `R`. It gives the character `ψ_N(u) = ψ(u₀₁ + u₁₂ + ⋯)` of `N`. A
**Whittaker functional** of a representation `ρ` of `GLₙ₊₁(R)` is a linear form `ℓ` with

`ℓ (ρ u v) = ψ_N(u) ℓ(v)` for `u ∈ N`.

A representation with a nonzero Whittaker functional is *generic*. The functional `ℓ` turns each
vector `v` into the Whittaker function `W_v(g) = ℓ (ρ g v)`, which satisfies
`W_v (u g) = ψ_N(u) W_v(g)` and `W_{ρ h v}(g) = W_v(g h)`. The space of these functions, with
`GLₙ₊₁(R)` acting by right translation, is the **Whittaker model** of `ρ`. If `ρ` is irreducible and
`ℓ ≠ 0`, the model is isomorphic to `ρ`. The Rankin–Selberg integrals for `GLₙ × GLₘ` are integrals
of products of Whittaker functions.

The functionals are linear forms without a continuity condition, as is right for smooth
representations over a nonarchimedean local field. For real and complex groups the forms have to be
continuous for the topology of a suitable completion, and that theory is not treated here.

Replacing `ψ` by `x ↦ ψ (c x)` for a central unit `c` does not change the space of functionals up
to the isomorphism `ℓ ↦ ℓ ∘ ρ(t)` with `t = diag(cⁿ, …, c, 1)`. So over a nonarchimedean local field
the dimension of the space of Whittaker functionals does not depend on the nontrivial continuous
character `ψ`.

## Main definitions

* `Representation.whittakerFunctionals ρ ψ`: the space of Whittaker functionals.
* `Representation.whittakerFunctionalsIntertwiningMapEquiv`: Whittaker functionals as the
  `N`-equivariant maps from `ρ` to the line of `ψ_N`.
* `Representation.IsWhittakerGeneric ρ ψ`: there is a nonzero Whittaker functional.
* `Representation.whittakerMap ℓ`: the map `v ↦ W_v` to the coinduced representation of `ψ_N`.
* `Representation.whittakerModel ℓ`: the space of the functions `W_v`.
* `Representation.whittakerModelEquiv`: for `ρ` irreducible and `ℓ ≠ 0`, the isomorphism of `ρ`
  with its Whittaker model.
* `Representation.whittakerFunctionalsComap f`: the pullback of functionals along an intertwining
  map `f`.
* `Representation.whittakerFunctionalsCongr`: the isomorphism `ℓ ↦ ℓ ∘ e` for a linear equivalence
  `e` that is equivariant up to a self-map of `N` compatible with the characters.
* `Representation.whittakerFunctionalsMulShiftEquiv`: the functionals for `ψ` and for
  `x ↦ ψ (c x)`, with `c` a central unit, correspond under translation by `diag(cⁿ, …, c, 1)`.

## Main results

* `Representation.mem_whittakerFunctionals_iff_comp_stabilizeGL`: a linear form is a Whittaker
  functional for `GLₙ₊₂(R)` exactly when it is one for `GLₙ₊₁(R)` and transforms by `ψ(xₙ)` under
  the last column.
* `Representation.whittakerMap_apply_mul_left`, `Representation.whittakerMap_apply_mul_right`: the
  two transformation laws of Whittaker functions;
  `Representation.whittakerMap_apply_diagonal_mul_mul`: the first one behind a diagonal matrix.
* `Representation.whittakerMap_apply_diagonal_eq_zero`: `W_v` vanishes at a diagonal matrix `t` if
  `v` is fixed by a transvection with entry `x` at `(i, i + 1)` and `ψ (tᵢ x tᵢ₊₁⁻¹) ≠ 1`.
* `Representation.norm_whittakerMap_apply_mul_left`: for a unitary character, the absolute value of
  `g ↦ ℓ (ρ g v)` is invariant on the left under upper-unitriangular matrices.
* `Representation.norm_whittakerMap_mul_diagonal_mul_apply_diagonal`: its values on diagonal
  matrices for the vector `ρ (u * diag(s) * k) v`, with `u` upper unitriangular.
* `Representation.whittakerMap_injective`: for `ρ` irreducible and `ℓ ≠ 0`, the vector `v` is
  determined by `W_v`.
* `Representation.finrank_whittakerModel_inf_weightSpace`: for `ρ` irreducible and `ℓ ≠ 0`, the
  functions in the Whittaker model on which a subgroup acts through a character form a space with
  the same `Module.finrank` as the vectors of `ρ` with this property.
* `Representation.whittakerModel_eq_of_rank_le_one`: if the Whittaker functionals form a space of
  dimension at most one, all nonzero functionals have the same Whittaker model.
* `Representation.whittakerModel_whittakerFunctionalsComap`: pulling a functional back along a
  surjective intertwining map does not change the Whittaker model.
* `Representation.nonempty_equiv_of_whittakerModel_eq`: irreducible representations with the same
  Whittaker model for nonzero functionals are equivalent.
* `Representation.whittakerFunctionals_apply_eq_zero`: a Whittaker functional vanishes on the
  vectors fixed by a unitriangular matrix `u` with `ψ_N(u) ≠ 1`.
* `Representation.whittakerFunctionals_eq_bot_of_forall_apply_eq_self`: for `n ≥ 1` and `ψ ≠ 1`,
  a representation on which `N` acts trivially has no nonzero Whittaker functional.
* `Representation.isLocallyConstant_whittakerMap`: the Whittaker functions of a smooth
  representation are locally constant.
* `Representation.exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero`: the constraint on the
  support of a Whittaker function of a smooth representation on the diagonal torus.
* `Representation.IsWhittakerGeneric.eventually_apply_eq_one`,
  `Representation.IsWhittakerGeneric.isLocallyConstant_addChar`: for `n ≥ 1`, a smooth
  representation can only be generic for characters `ψ` that are trivial on a neighbourhood of `0`,
  and hence locally constant, and `Representation.IsWhittakerGeneric.continuous_addChar`: with
  values in the unit circle, `ψ` is continuous.
* `Representation.IsWhittakerGeneric.not_moduleFinite`: for `n ≥ 1` and `ψ ≠ 1`, a smooth generic
  representation over a nondiscrete topological division ring, with coefficients in a commutative
  ring without zero divisors, is not finitely generated as a module.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n, F), where F is a local
  non-Archimedean field*, Russian Math. Surveys 31:3 (1976), 1–68, §5.
* H. Jacquet, *Archimedean Rankin–Selberg integrals*, in *Automorphic Forms and L-functions II:
  Local Aspects*, Contemp. Math. 489 (2009), 57–172, §2.
-/

public section

open Matrix Module TauCeti TauCeti.UpperUnitriangularGroup
open scoped Topology

namespace Representation

section Ring

variable {R k V V' : Type*} [Ring R] [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] {n : ℕ}

/-! ### Whittaker functionals -/

section Functional

variable (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)

/-- The space of **Whittaker functionals** of a representation `ρ` of `GLₙ₊₁(R)` for an additive
character `ψ` of `R`: the linear forms `ℓ` with `ℓ (ρ u v) = ψ (∑ᵢ uᵢ,ᵢ₊₁) ℓ(v)` for every upper
unitriangular matrix `u` (`Representation.mem_whittakerFunctionals_iff`). For `n = 0` this is the
whole dual. -/
def whittakerFunctionals : Submodule k (Dual k V) :=
  charEigenspace (dual (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype))
    (adjacentChar ψ 1)⁻¹

/-- The Whittaker functionals are the eigenvectors of `N` in the dual representation for the inverse
of the character `ψ_N`. -/
theorem whittakerFunctionals_def : ρ.whittakerFunctionals ψ =
    charEigenspace (dual (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype))
      (adjacentChar ψ 1)⁻¹ :=
  (rfl)

variable {ρ ψ}

theorem mem_whittakerFunctionals_iff {ℓ : Dual k V} :
    ℓ ∈ ρ.whittakerFunctionals ψ ↔ ∀ u ∈ upperUnitriangularGroup (Fin (n + 1)) R, ∀ v,
      ℓ (ρ u v) = ψ (∑ i : Fin n, u i.castSucc i.succ) * ℓ v := by
  rw [whittakerFunctionals, mem_charEigenspace_dual_iff, Subtype.forall]
  simp [adjacentChar_apply]

/-- A Whittaker functional transforms under an upper unitriangular matrix `u` by
`ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
theorem whittakerFunctionals_apply_apply (ℓ : ρ.whittakerFunctionals ψ)
    {u : GL (Fin (n + 1)) R} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R) (v : V) :
    (ℓ : Dual k V) (ρ u v) = ψ (∑ i : Fin n, u i.castSucc i.succ) * (ℓ : Dual k V) v :=
  mem_whittakerFunctionals_iff.1 ℓ.property u hu v

/-- **Whittaker functionals, one column at a time.** A linear form is a Whittaker functional of a
representation of `GLₙ₊₂(R)` exactly when it transforms by `ψ(xₙ)` under the matrices
`[[1, x], [0, 1]]` and is a Whittaker functional for the action of `GLₙ₊₁(R)` in the upper left
corner. -/
theorem mem_whittakerFunctionals_iff_comp_stabilizeGL
    {ρ : Representation k (GL (Fin (n + 2)) R) V} {ℓ : Dual k V} :
    ℓ ∈ ρ.whittakerFunctionals ψ ↔
      (∀ x v, ℓ (ρ (leftCornerGL 1 x) v) = ψ (x (Fin.last n)) * ℓ v) ∧
        ℓ ∈ whittakerFunctionals (n := n) (ρ.comp (stabilizeGL R (Nat.le_succ (n + 1)))) ψ := by
  rw [mem_whittakerFunctionals_iff, mem_whittakerFunctionals_iff]
  refine ⟨fun h ↦ ⟨fun x v ↦ ?_, fun u hu v ↦ ?_⟩, fun ⟨h1, h2⟩ u hu v ↦ ?_⟩
  · rw [h _ (leftCornerGL_mem_upperUnitriangularGroup_iff.2 (one_mem _)), Fin.sum_univ_castSucc]
    simp [← Fin.castSucc_succ, Fin.ext_iff]
  · rw [MonoidHom.comp_apply, ← leftCornerGL_zero,
      h _ (leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu), Fin.sum_univ_castSucc]
    simp [← Fin.castSucc_succ]
  · obtain ⟨⟨u', y⟩, h⟩ := lastColumnEquiv.surjective ⟨u, hu⟩
    have hu' : u = leftCornerGL 1 y * leftCornerGL (u' : GL (Fin (n + 1)) R) 0 := by
      simpa using (congrArg Subtype.val h).symm
    have h3 := h2 u' u'.property v
    rw [MonoidHom.comp_apply, ← leftCornerGL_zero] at h3
    rw [hu', map_mul, mul_apply_eq_comp, h1, h3, Fin.sum_univ_castSucc]
    simp [AddChar.map_add_eq_mul, ← Fin.castSucc_succ, mul_left_comm, mul_assoc]

variable (ρ ψ) in
/-- The Whittaker functionals are the equivariant maps, for the group `N` of upper unitriangular
matrices, from `ρ` to the line of the character `ψ_N`. -/
def whittakerFunctionalsIntertwiningMapEquiv : ρ.whittakerFunctionals ψ ≃ₗ[k]
    IntertwiningMap (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype)
      (ofLinearCharacter (adjacentChar ψ 1)) :=
  (LinearEquiv.ofEq _ _ (whittakerFunctionals_def ρ ψ)).trans (dualCharEigenspaceEquiv _ _)

/-- The equivariant map of a Whittaker functional `ℓ` is `ℓ`. -/
@[simp]
theorem whittakerFunctionalsIntertwiningMapEquiv_apply_apply (ℓ : ρ.whittakerFunctionals ψ)
    (v : V) : whittakerFunctionalsIntertwiningMapEquiv ρ ψ ℓ v = (ℓ : Dual k V) v := by
  simp [whittakerFunctionalsIntertwiningMapEquiv]

/-- The Whittaker functional of an equivariant map is its underlying linear form. -/
@[simp]
theorem coe_whittakerFunctionalsIntertwiningMapEquiv_symm_apply
    (f : IntertwiningMap (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype)
      (ofLinearCharacter (adjacentChar ψ 1))) :
    ((whittakerFunctionalsIntertwiningMapEquiv ρ ψ).symm f : Dual k V) = f.toLinearMap := by
  simp [whittakerFunctionalsIntertwiningMapEquiv]

/-- For `GL₁` every linear form is a Whittaker functional. -/
@[simp]
theorem whittakerFunctionals_fin_one (ρ : Representation k (GL (Fin (0 + 1)) R) V)
    (ψ : AddChar R kˣ) : ρ.whittakerFunctionals ψ = ⊤ := by
  refine eq_top_iff.2 fun ℓ _ ↦ mem_whittakerFunctionals_iff.2 fun u hu v ↦ ?_
  have hu1 : u = 1 := by
    ext i j
    obtain rfl : i = j := Fin.ext (by omega)
    simpa using (mem_iff.1 hu).apply_diag i
  simp [hu1]

/-- **Pullback of Whittaker functionals** along an intertwining map `f`: the linear map
`ℓ ↦ ℓ ∘ f`. -/
def whittakerFunctionalsComap {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    (f : IntertwiningMap ρ' ρ) : ρ.whittakerFunctionals ψ →ₗ[k] ρ'.whittakerFunctionals ψ :=
  (LinearEquiv.ofEq _ _ (whittakerFunctionals_def ρ' ψ).symm).toLinearMap ∘ₗ
    (f.res (upperUnitriangularGroup (Fin (n + 1)) R).subtype).dualMap.charEigenspaceMap _ ∘ₗ
      (LinearEquiv.ofEq _ _ (whittakerFunctionals_def ρ ψ)).toLinearMap

/-- The pullback of `ℓ` along `f` is `ℓ ∘ f`. -/
@[simp]
theorem coe_whittakerFunctionalsComap_apply {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    (f : IntertwiningMap ρ' ρ) (ℓ : ρ.whittakerFunctionals ψ) :
    (whittakerFunctionalsComap f ℓ : Dual k V') = (ℓ : Dual k V) ∘ₗ f.toLinearMap := by
  ext v
  simp [whittakerFunctionalsComap]

/-- The composite of a Whittaker functional with an intertwining map is a Whittaker functional. -/
theorem comp_mem_whittakerFunctionals {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    {ℓ : Dual k V} (hℓ : ℓ ∈ ρ.whittakerFunctionals ψ) (f : IntertwiningMap ρ' ρ) :
    ℓ ∘ₗ f.toLinearMap ∈ ρ'.whittakerFunctionals ψ := by
  rw [← coe_whittakerFunctionalsComap_apply f ⟨ℓ, hℓ⟩]
  exact Subtype.property _

/-- **Transport of Whittaker functionals**: a linear equivalence `e : V' ≃ V` that intertwines the
action of `u` on `V'` with the action of `τ u` on `V`, for a surjective self-map `τ` of the group of
upper unitriangular matrices with `ψ_N (τ u) = ψ'_N (u)`, gives the isomorphism `ℓ ↦ ℓ ∘ e` from the
`ψ`-Whittaker functionals of `V` to the `ψ'`-Whittaker functionals of `V'`. -/
def whittakerFunctionalsCongr {ρ' : Representation k (GL (Fin (n + 1)) R) V'} {ψ' : AddChar R kˣ}
    (e : V' ≃ₗ[k] V)
    {τ : upperUnitriangularGroup (Fin (n + 1)) R → upperUnitriangularGroup (Fin (n + 1)) R}
    (hτ : Function.Surjective τ)
    (he : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) v, e (ρ' u v) = ρ (τ u) (e v))
    (hψ : ∀ u, adjacentChar ψ 1 (τ u) = adjacentChar ψ' 1 u) :
    ρ.whittakerFunctionals ψ ≃ₗ[k] ρ'.whittakerFunctionals ψ' :=
  (LinearEquiv.ofEq _ _ (by
    ext ℓ
    rw [Submodule.mem_comap, whittakerFunctionals_def, whittakerFunctionals_def,
      mem_charEigenspace_dual_iff, mem_charEigenspace_dual_iff, hτ.forall]
    simp [e.surjective.forall, he, hψ])).trans (e.dualMap.ofSubmodule' (ρ'.whittakerFunctionals ψ'))

/-- The transport of `ℓ` along `e` is `ℓ ∘ e`. -/
@[simp]
theorem coe_whittakerFunctionalsCongr_apply {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    {ψ' : AddChar R kˣ} (e : V' ≃ₗ[k] V)
    {τ : upperUnitriangularGroup (Fin (n + 1)) R → upperUnitriangularGroup (Fin (n + 1)) R}
    (hτ : Function.Surjective τ)
    (he : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) v, e (ρ' u v) = ρ (τ u) (e v))
    (hψ : ∀ u, adjacentChar ψ 1 (τ u) = adjacentChar ψ' 1 u) (ℓ : ρ.whittakerFunctionals ψ) :
    (whittakerFunctionalsCongr e hτ he hψ ℓ : Dual k V') = (ℓ : Dual k V) ∘ₗ e.toLinearMap := by
  ext v
  simp [whittakerFunctionalsCongr]

/-- The inverse of the transport along `e` is `ℓ ↦ ℓ ∘ e⁻¹`. -/
@[simp]
theorem coe_whittakerFunctionalsCongr_symm_apply {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    {ψ' : AddChar R kˣ} (e : V' ≃ₗ[k] V)
    {τ : upperUnitriangularGroup (Fin (n + 1)) R → upperUnitriangularGroup (Fin (n + 1)) R}
    (hτ : Function.Surjective τ)
    (he : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) v, e (ρ' u v) = ρ (τ u) (e v))
    (hψ : ∀ u, adjacentChar ψ 1 (τ u) = adjacentChar ψ' 1 u) (ℓ : ρ'.whittakerFunctionals ψ') :
    ((whittakerFunctionalsCongr e hτ he hψ).symm ℓ : Dual k V) =
      (ℓ : Dual k V') ∘ₗ e.symm.toLinearMap := by
  ext v
  simp [whittakerFunctionalsCongr]

/-- A Whittaker functional vanishes on every vector fixed by a unitriangular matrix `u` with
`ψ (∑ᵢ uᵢ,ᵢ₊₁) ≠ 1`. -/
theorem whittakerFunctionals_apply_eq_zero [NoZeroDivisors k] (ℓ : ρ.whittakerFunctionals ψ)
    {u : GL (Fin (n + 1)) R} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R)
    (hψ : ψ (∑ i : Fin n, u i.castSucc i.succ) ≠ 1) {v : V} (hv : ρ u v = v) :
    (ℓ : Dual k V) v = 0 := by
  rw [← whittakerFunctionalsIntertwiningMapEquiv_apply_apply]
  exact IntertwiningMap.apply_eq_zero_of_apply_eq_self _ (g := ⟨u, hu⟩)
    (by simpa [adjacentChar_apply] using hψ) hv

/-- **A representation trivial on unitriangular matrices has no Whittaker functional**, if `n ≥ 1`
and `ψ` is nontrivial. This applies to every character of the determinant. -/
theorem whittakerFunctionals_eq_bot_of_forall_apply_eq_self [NoZeroDivisors k] [NeZero n]
    (hρ : ∀ u ∈ upperUnitriangularGroup (Fin (n + 1)) R, ∀ v, ρ u v = v) (hψ : ψ ≠ 1) :
    ρ.whittakerFunctionals ψ = ⊥ := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  refine (Submodule.eq_bot_iff _).2 fun ℓ hℓ ↦ LinearMap.ext fun v ↦ ?_
  have hu := (UpperUnitriangularGroup.transvection (0 : Fin n).castSucc_lt_succ x).property
  refine whittakerFunctionals_apply_eq_zero ⟨ℓ, hℓ⟩ hu ?_ (hρ _ hu v)
  have h := adjacentChar_transvection ψ 1 (0 : Fin n) x
  simp only [adjacentChar_apply, Pi.one_apply, one_mul] at h
  rwa [h]

end Functional

/-! ### Whittaker functions and the Whittaker model -/

section Model

variable {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

variable (ρ ψ) in
/-- **Frobenius reciprocity for Whittaker functionals**: they correspond to the equivariant maps
from `ρ` to the space of functions `W` on `GLₙ₊₁(R)` with `W (u g) = ψ (∑ᵢ uᵢ,ᵢ₊₁) W(g)` for `u`
upper unitriangular, by `ℓ ↦ (v ↦ (g ↦ ℓ (ρ g v)))`. -/
def whittakerFunctionalsEquiv : ρ.whittakerFunctionals ψ ≃ₗ[k]
    IntertwiningMap ρ ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype) :=
  (whittakerFunctionalsIntertwiningMapEquiv ρ ψ).trans (coindLiftEquiv _ _ _)

/-- The **Whittaker realization** attached to a Whittaker functional `ℓ`: the equivariant map
sending `v` to the Whittaker function `W_v(g) = ℓ (ρ g v)`. -/
def whittakerMap (ℓ : ρ.whittakerFunctionals ψ) :
    IntertwiningMap ρ ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype) :=
  whittakerFunctionalsEquiv ρ ψ ℓ

@[simp]
theorem whittakerFunctionalsEquiv_apply (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerFunctionalsEquiv ρ ψ ℓ = whittakerMap ℓ :=
  (rfl)

/-- A Whittaker functional is recovered from an equivariant map by evaluation at `1`. -/
@[simp]
theorem coe_whittakerFunctionalsEquiv_symm_apply
    (Φ : IntertwiningMap ρ ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype)) (v : V) :
    ((whittakerFunctionalsEquiv ρ ψ).symm Φ : Dual k V) v = (Φ v).val 1 := by
  simp [whittakerFunctionalsEquiv]

/-- The Whittaker function of `v` is `W_v(g) = ℓ (ρ g v)`. -/
@[simp]
theorem whittakerMap_apply_apply (ℓ : ρ.whittakerFunctionals ψ) (v : V)
    (g : GL (Fin (n + 1)) R) : (whittakerMap ℓ v).val g = (ℓ : Dual k V) (ρ g v) := by
  simp [whittakerMap, whittakerFunctionalsEquiv]

/-- Whittaker functions transform on the left under a unitriangular matrix `u` by
`ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
theorem whittakerMap_apply_mul_left (ℓ : ρ.whittakerFunctionals ψ) (v : V)
    {u : GL (Fin (n + 1)) R} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R)
    (g : GL (Fin (n + 1)) R) :
    (whittakerMap ℓ v).val (u * g) =
      ψ (∑ i : Fin n, u i.castSucc i.succ) * (whittakerMap ℓ v).val g := by
  simp [whittakerFunctionals_apply_apply ℓ hu]

/-- Translating a Whittaker function on the right by `h` gives the Whittaker function of
`ρ h v`. -/
theorem whittakerMap_apply_mul_right (ℓ : ρ.whittakerFunctionals ψ) (v : V)
    (g h : GL (Fin (n + 1)) R) :
    (whittakerMap ℓ v).val (g * h) = (whittakerMap ℓ (ρ h v)).val g := by
  simp

section Unitary

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GL (Fin (n + 1)) R) V} {ψ : AddChar R Circle}

/-- For a unitary character `ψ`, the absolute value of a Whittaker function is invariant on the left
under upper unitriangular matrices. -/
theorem norm_whittakerMap_apply_mul_left (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (v : V) {u : GL (Fin (n + 1)) R} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R)
    (g : GL (Fin (n + 1)) R) :
    ‖(whittakerMap ℓ v).val (u * g)‖ = ‖(whittakerMap ℓ v).val g‖ := by
  rw [whittakerMap_apply_mul_left ℓ v hu, norm_mul]
  simp

/-- For a unitary character `ψ` and `g = u * diag(s) * k` with `u` upper unitriangular, the absolute
value of `W_{ρ(g) v}` at `diag(t)` is that of `W_{ρ(k) v}` at `diag(t s)`. -/
theorem norm_whittakerMap_mul_diagonal_mul_apply_diagonal
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) (v : V)
    {u : GL (Fin (n + 1)) R} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R)
    (t s : Fin (n + 1) → Rˣ) (k : GL (Fin (n + 1)) R) :
    ‖(whittakerMap ℓ (ρ (u * GeneralLinearGroup.diagonal s * k) v)).val
        (GeneralLinearGroup.diagonal t)‖ =
      ‖(whittakerMap ℓ (ρ k v)).val (GeneralLinearGroup.diagonal (t * s))‖ := by
  have hconj := (UpperUnitriangularGroup.diagGLConj t ⟨u, hu⟩).property
  rw [UpperUnitriangularGroup.coe_diagGLConj_apply] at hconj
  rw [← norm_whittakerMap_apply_mul_left ℓ (ρ k v) hconj, ← whittakerMap_apply_mul_right,
    ← whittakerMap_apply_mul_right, map_mul]
  congr 2
  group

end Unitary

/-- **A vanishing criterion for Whittaker functions.** If `u` fixes `v` and `g u g⁻¹` is
unitriangular with `ψ_N (g u g⁻¹) ≠ 1`, then `W_v(g) = 0`. For `g` diagonal this bounds the
support of `W_v` on the torus. -/
theorem whittakerMap_apply_eq_zero [NoZeroDivisors k] (ℓ : ρ.whittakerFunctionals ψ) {v : V}
    {g u : GL (Fin (n + 1)) R} (hv : ρ u v = v)
    (hu : g * u * g⁻¹ ∈ upperUnitriangularGroup (Fin (n + 1)) R)
    (hψ : ψ (∑ i : Fin n, (g * u * g⁻¹) i.castSucc i.succ) ≠ 1) :
    (whittakerMap ℓ v).val g = 0 := by
  rw [whittakerMap_apply_apply]
  exact whittakerFunctionals_apply_eq_zero ℓ hu hψ (by simp [hv])

/-- **A vanishing criterion on the torus.** If `v` is fixed by the transvection with entry `x` at
`(i, i + 1)` and `ψ (tᵢ x tᵢ₊₁⁻¹) ≠ 1`, then `W_v(diag(t₀, …, tₙ)) = 0`. -/
theorem whittakerMap_apply_diagonal_eq_zero [NoZeroDivisors k] (ℓ : ρ.whittakerFunctionals ψ)
    {v : V} {t : Fin (n + 1) → Rˣ} {i : Fin n} {x : R}
    (hv : ρ (transvectionUnit i.castSucc_lt_succ.ne x) v = v)
    (hψ : ψ (t i.castSucc * x * ↑(t i.succ)⁻¹) ≠ 1) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) = 0 := by
  have hconj := diagGL_mul_transvectionUnit_mul_inv i.castSucc_lt_succ.ne t x
  rw [← coe_transvection i.castSucc_lt_succ (t i.castSucc * x * ↑(t i.succ)⁻¹)] at hconj
  have hadj := adjacentChar_transvection ψ 1 i (t i.castSucc * x * ↑(t i.succ)⁻¹)
  simp only [adjacentChar_apply, Pi.one_apply, one_mul] at hadj
  refine whittakerMap_apply_eq_zero ℓ hv ?_ ?_
  · rw [hconj]
    exact Subtype.property _
  · rwa [hconj, hadj]

/-- **Moving a unitriangular matrix past the torus.** For `t` diagonal and `u` unitriangular,
`W_v(t u g) = ψ (∑ᵢ tᵢ uᵢ,ᵢ₊₁ tᵢ₊₁⁻¹) W_v(t g)`. -/
theorem whittakerMap_apply_diagonal_mul_mul (ℓ : ρ.whittakerFunctionals ψ) (v : V)
    (t : Fin (n + 1) → Rˣ) {u : GL (Fin (n + 1)) R}
    (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R) :
    (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t * u * g) =
      ψ (∑ i : Fin n, t i.castSucc * u i.castSucc i.succ * ((t i.succ)⁻¹ : Rˣ)) *
        (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t * g) := by
  have h := whittakerMap_apply_mul_left ℓ v (diagGLConj t ⟨u, hu⟩).property
    (GeneralLinearGroup.diagonal t * g)
  simp only [coe_diagGLConj_apply_apply] at h
  rwa [coe_diagGLConj_apply, ← mul_assoc, inv_mul_cancel_right] at h

/-- The Whittaker realization vanishes exactly when the functional does. -/
@[simp]
theorem whittakerMap_eq_zero_iff {ℓ : ρ.whittakerFunctionals ψ} : whittakerMap ℓ = 0 ↔ ℓ = 0 :=
  (whittakerFunctionalsEquiv ρ ψ).map_eq_zero_iff

/-- The zero functional gives the zero map. -/
@[simp]
theorem whittakerMap_zero : whittakerMap (0 : ρ.whittakerFunctionals ψ) = 0 :=
  (whittakerFunctionalsEquiv ρ ψ).map_zero

/-- The Whittaker realization is additive in the functional. -/
@[simp]
theorem whittakerMap_add (ℓ ℓ' : ρ.whittakerFunctionals ψ) :
    whittakerMap (ℓ + ℓ') = whittakerMap ℓ + whittakerMap ℓ' :=
  (whittakerFunctionalsEquiv ρ ψ).map_add ℓ ℓ'

/-- Rescaling the functional rescales the Whittaker realization. -/
@[simp]
theorem whittakerMap_smul (c : k) (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerMap (c • ℓ) = c • whittakerMap ℓ :=
  (whittakerFunctionalsEquiv ρ ψ).map_smul c ℓ

/-- The Whittaker realization for a pulled back functional `ℓ ∘ f` is the composite of the one for
`ℓ` with `f`. -/
@[simp]
theorem whittakerMap_whittakerFunctionalsComap {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    (f : IntertwiningMap ρ' ρ) (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerMap (whittakerFunctionalsComap f ℓ) = (whittakerMap ℓ).comp f := by
  ext v g
  simp [f.isIntertwining]

/-- The **Whittaker model** of `ρ` attached to a Whittaker functional `ℓ`: the space of the
Whittaker functions `W_v(g) = ℓ (ρ g v)`, on which the group acts by right translation. -/
def whittakerModel (ℓ : ρ.whittakerFunctionals ψ) :
    Subrepresentation ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype) :=
  (whittakerMap ℓ).range

/-- The Whittaker model is the range of the Whittaker realization. -/
theorem whittakerModel_eq_range (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerModel ℓ = (whittakerMap ℓ).range :=
  (rfl)

/-- The elements of the Whittaker model are the functions `g ↦ ℓ (ρ g v)`. -/
theorem mem_whittakerModel_iff {ℓ : ρ.whittakerFunctionals ψ}
    {W : (ofLinearCharacter (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype} :
    W ∈ whittakerModel ℓ ↔ ∃ v, ∀ g, W.val g = (ℓ : Dual k V) (ρ g v) := by
  simp only [whittakerModel_eq_range, IntertwiningMap.mem_range, Subtype.ext_iff, funext_iff,
    whittakerMap_apply_apply, eq_comm]

@[simp]
theorem whittakerMap_mem_whittakerModel (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    whittakerMap ℓ v ∈ whittakerModel ℓ :=
  mem_whittakerModel_iff.2 ⟨v, whittakerMap_apply_apply ℓ v⟩

/-- The Whittaker model is zero exactly when the functional is. -/
@[simp]
theorem whittakerModel_eq_bot_iff {ℓ : ρ.whittakerFunctionals ψ} :
    whittakerModel ℓ = ⊥ ↔ ℓ = 0 := by
  rw [whittakerModel_eq_range, ← IntertwiningMap.eq_zero_iff_range_eq_bot, whittakerMap_eq_zero_iff]

/-- Pulling back a Whittaker functional along a surjective intertwining map, for instance along an
equivalence, does not change the Whittaker model. -/
theorem whittakerModel_whittakerFunctionalsComap
    {ρ' : Representation k (GL (Fin (n + 1)) R) V'} (f : IntertwiningMap ρ' ρ)
    (hf : Function.Surjective f) (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerModel (whittakerFunctionalsComap f ℓ) = whittakerModel ℓ := by
  ext W
  refine mem_whittakerModel_iff.trans (Iff.trans ?_ mem_whittakerModel_iff.symm)
  simp [hf.exists, f.isIntertwining]

/-- Rescaling the functional can only make the Whittaker model smaller. -/
theorem whittakerModel_smul_le (c : k) (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerModel (c • ℓ) ≤ whittakerModel ℓ := fun _ hW ↦
  let ⟨v, hv⟩ := mem_whittakerModel_iff.1 hW
  mem_whittakerModel_iff.2 ⟨c • v, fun g ↦ by simp [hv]⟩

/-- Rescaling the functional by a unit does not change the Whittaker model. -/
@[simp]
theorem whittakerModel_units_smul (c : kˣ) (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerModel (c • ℓ) = whittakerModel ℓ :=
  (whittakerModel_smul_le (c : k) ℓ).antisymm <| by
    simpa [← Units.smul_def] using whittakerModel_smul_le ((c⁻¹ : kˣ) : k) (c • ℓ)

end Model

/-! ### Genericity -/

section Generic

variable (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)

/-- A representation of `GLₙ₊₁(R)` is **generic** for the additive character `ψ` if it has a
nonzero Whittaker functional for `ψ`. -/
def IsWhittakerGeneric : Prop :=
  ρ.whittakerFunctionals ψ ≠ ⊥

variable {ρ ψ}

theorem isWhittakerGeneric_iff_ne_bot : ρ.IsWhittakerGeneric ψ ↔ ρ.whittakerFunctionals ψ ≠ ⊥ :=
  Iff.rfl

theorem isWhittakerGeneric_iff_exists :
    ρ.IsWhittakerGeneric ψ ↔ ∃ ℓ ∈ ρ.whittakerFunctionals ψ, ℓ ≠ 0 :=
  isWhittakerGeneric_iff_ne_bot.trans (Submodule.ne_bot_iff _)

/-- A representation is generic exactly when it has a nonzero equivariant map to the functions `W`
on `GLₙ₊₁(R)` with `W (u g) = ψ (∑ᵢ uᵢ,ᵢ₊₁) W(g)`. -/
theorem isWhittakerGeneric_iff_exists_intertwiningMap :
    ρ.IsWhittakerGeneric ψ ↔
      ∃ Φ : IntertwiningMap ρ ((ofLinearCharacter (adjacentChar ψ 1)).coind
        (upperUnitriangularGroup (Fin (n + 1)) R).subtype), Φ ≠ 0 := by
  rw [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (whittakerFunctionalsEquiv ρ ψ).toEquiv.nontrivial_congr, nontrivial_iff_exists_ne 0]

/-- A representation with a generic quotient is generic. -/
theorem IsWhittakerGeneric.of_surjective {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    (hρ : ρ.IsWhittakerGeneric ψ) (f : IntertwiningMap ρ' ρ) (hf : Function.Surjective f) :
    ρ'.IsWhittakerGeneric ψ := by
  obtain ⟨ℓ, hℓ, h0⟩ := isWhittakerGeneric_iff_exists.1 hρ
  refine isWhittakerGeneric_iff_exists.2 ⟨_, comp_mem_whittakerFunctionals hℓ f, fun h ↦ h0 ?_⟩
  exact LinearMap.ext (hf.forall.2 (LinearMap.congr_fun h))

/-- Genericity is invariant under equivalence of representations. -/
theorem Equiv.isWhittakerGeneric_iff {ρ' : Representation k (GL (Fin (n + 1)) R) V'}
    (e : ρ.Equiv ρ') : ρ.IsWhittakerGeneric ψ ↔ ρ'.IsWhittakerGeneric ψ :=
  ⟨fun h ↦ h.of_surjective e.symm.toIntertwiningMap e.symm.toLinearEquiv.surjective,
    fun h ↦ h.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective⟩

/-- A representation trivial on unitriangular matrices is not generic for a nontrivial character,
if `n ≥ 1`. -/
theorem not_isWhittakerGeneric_of_forall_apply_eq_self [NoZeroDivisors k] [NeZero n]
    (hρ : ∀ u ∈ upperUnitriangularGroup (Fin (n + 1)) R, ∀ v, ρ u v = v) (hψ : ψ ≠ 1) :
    ¬ ρ.IsWhittakerGeneric ψ :=
  isWhittakerGeneric_iff_ne_bot.not_left.2
    (whittakerFunctionals_eq_bot_of_forall_apply_eq_self hρ hψ)

end Generic

/-! ### Independence of the additive character -/

section MulShift

variable {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

variable (ρ ψ) in
/-- **The Whittaker functionals for `ψ` and for `x ↦ ψ (c x)` correspond under a diagonal
translation**, for a central unit `c`: the isomorphism `ℓ ↦ ℓ ∘ ρ(t)` between the two spaces, where
`t` is the diagonal matrix with entries `cⁿ, …, c, 1`. -/
noncomputable def whittakerFunctionalsMulShiftEquiv (c : Rˣ) (hc : ∀ x : R, Commute (c : R) x) :
    ρ.whittakerFunctionals ψ ≃ₗ[k] ρ.whittakerFunctionals (ψ.mulShift (c : R)) :=
  let t : GL (Fin (n + 1)) R := GeneralLinearGroup.diagonal fun i ↦ c ^ (n - i : ℕ)
  whittakerFunctionalsCongr (LinearMap.GeneralLinearGroup.generalLinearEquiv k V (ρ.toHomUnits t))
    (diagGLConj fun i : Fin (n + 1) ↦ c ^ (n - i : ℕ)).surjective
    (fun u v ↦ by simp [t, coe_diagGLConj_apply, ← mul_apply_eq_comp, ← map_mul])
    fun u ↦ by simp [← adjacentChar_comp_diagGLConj_pow ψ c hc]

/-- The isomorphism between the functionals for `ψ` and for `x ↦ ψ (c x)` is `ℓ ↦ ℓ ∘ ρ(t)` with
`t = diag(cⁿ, …, c, 1)`. -/
@[simp]
theorem coe_whittakerFunctionalsMulShiftEquiv_apply (c : Rˣ) (hc : ∀ x : R, Commute (c : R) x)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    (whittakerFunctionalsMulShiftEquiv ρ ψ c hc ℓ : Dual k V) v =
      (ℓ : Dual k V) (ρ (GeneralLinearGroup.diagonal fun i : Fin (n + 1) ↦ c ^ (n - i : ℕ)) v) := by
  simp [whittakerFunctionalsMulShiftEquiv]

/-- The inverse of the isomorphism between the functionals for `ψ` and for `x ↦ ψ (c x)` is
`ℓ ↦ ℓ ∘ ρ(t⁻¹)` with `t = diag(cⁿ, …, c, 1)`. -/
@[simp]
theorem coe_whittakerFunctionalsMulShiftEquiv_symm_apply (c : Rˣ)
    (hc : ∀ x : R, Commute (c : R) x) (ℓ : ρ.whittakerFunctionals (ψ.mulShift (c : R))) (v : V) :
    ((whittakerFunctionalsMulShiftEquiv ρ ψ c hc).symm ℓ : Dual k V) v =
      (ℓ : Dual k V)
        (ρ (GeneralLinearGroup.diagonal fun i : Fin (n + 1) ↦ c ^ (n - i : ℕ))⁻¹ v) := by
  obtain ⟨ℓ, rfl⟩ := (whittakerFunctionalsMulShiftEquiv ρ ψ c hc).surjective ℓ
  rw [LinearEquiv.symm_apply_apply, coe_whittakerFunctionalsMulShiftEquiv_apply, self_inv_apply]

variable (ρ ψ) in
/-- The space of Whittaker functionals for `x ↦ ψ (c x)`, with `c` a central unit, has the same
rank as the one for `ψ`. -/
theorem rank_whittakerFunctionals_mulShift (c : Rˣ) (hc : ∀ x : R, Commute (c : R) x) :
    Module.rank k (ρ.whittakerFunctionals (ψ.mulShift (c : R))) =
      Module.rank k (ρ.whittakerFunctionals ψ) :=
  (whittakerFunctionalsMulShiftEquiv ρ ψ c hc).rank_eq.symm

/-- Genericity for `ψ` and for `x ↦ ψ (c x)`, with `c` a central unit, are equivalent. -/
@[simp]
theorem isWhittakerGeneric_mulShift_iff (c : Rˣ) (hc : ∀ x : R, Commute (c : R) x) :
    ρ.IsWhittakerGeneric (ψ.mulShift (c : R)) ↔ ρ.IsWhittakerGeneric ψ := by
  simp only [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (whittakerFunctionalsMulShiftEquiv ρ ψ c hc).symm.toEquiv.nontrivial_congr

/-- Genericity for `ψ` and for `ψ⁻¹` are equivalent. -/
@[simp]
theorem isWhittakerGeneric_inv_iff : ρ.IsWhittakerGeneric ψ⁻¹ ↔ ρ.IsWhittakerGeneric ψ := by
  simpa [AddChar.inv_mulShift] using
    isWhittakerGeneric_mulShift_iff (ρ := ρ) (ψ := ψ) (-1) fun x ↦ by simp

end MulShift

/-! ### Twists by characters of the determinant -/

section CommRing

variable {R : Type*} [CommRing R] {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

variable (ρ ψ) in
/-- Twisting a representation by a character of the determinant does not change its Whittaker
functionals, as unitriangular matrices have determinant one. -/
@[simp]
theorem whittakerFunctionals_charTwist_det (μ : Rˣ →* kˣ) :
    (charTwist (μ.comp GeneralLinearGroup.det) ρ).whittakerFunctionals ψ =
      ρ.whittakerFunctionals ψ := by
  ext ℓ
  simp only [mem_whittakerFunctionals_iff]
  refine forall₂_congr fun u hu ↦ ?_
  have hdet : GeneralLinearGroup.det u = 1 := Units.ext (mem_iff.1 hu).det_eq_one
  simp [hdet]

/-- Twisting by a character of the determinant preserves genericity. -/
@[simp]
theorem isWhittakerGeneric_charTwist_det_iff (μ : Rˣ →* kˣ) :
    (charTwist (μ.comp GeneralLinearGroup.det) ρ).IsWhittakerGeneric ψ ↔
      ρ.IsWhittakerGeneric ψ := by
  rw [isWhittakerGeneric_iff_ne_bot, whittakerFunctionals_charTwist_det,
    isWhittakerGeneric_iff_ne_bot]

end CommRing

/-! ### Smooth representations -/

section Smooth

variable [TopologicalSpace R] {ρ : Representation k (GL (Fin (n + 1)) R) V} [IsSmooth ρ]
  {ψ : AddChar R kˣ}

variable (ρ ψ) in
/-- **The support of a Whittaker function on the torus.** For a vector `v` of a smooth
representation there is a neighbourhood `U` of `0` such that, for every Whittaker functional, the
Whittaker function of `v` can be nonzero at `diag(t₀, …, tₙ)` only if `ψ` is trivial on
`tᵢ U tᵢ₊₁⁻¹` for every `i`. -/
theorem exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero [ContinuousNeg R]
    [NoZeroDivisors k] (v : V) :
    ∃ U ∈ 𝓝 (0 : R), ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Rˣ),
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) ≠ 0 →
        ∀ (i : Fin n), ∀ x ∈ U, ψ (t i.castSucc * x * ↑(t i.succ)⁻¹) = 1 := by
  have hU (i : Fin n) : ∀ᶠ x in 𝓝 (0 : R), ρ (transvectionUnit i.castSucc_lt_succ.ne x) v = v :=
    ((IsSmooth.isOpen_stabilizer v).preimage
      (continuous_transvectionUnit i.castSucc_lt_succ.ne)).mem_nhds (by simp)
  refine ⟨_, Filter.eventually_all.2 hU, fun ℓ t ht i x hx ↦ ?_⟩
  by_contra hne
  exact ht (whittakerMap_apply_diagonal_eq_zero ℓ (hx i) hne)

/-- If a smooth representation of `GLₙ₊₁(R)`, `n ≥ 1`, has a nonzero Whittaker functional for `ψ`,
then `ψ` is trivial on a neighbourhood of `0`. -/
theorem IsWhittakerGeneric.eventually_apply_eq_one [ContinuousNeg R] [NoZeroDivisors k] [NeZero n]
    (h : ρ.IsWhittakerGeneric ψ) : ∀ᶠ y in 𝓝 (0 : R), ψ y = 1 := by
  obtain ⟨ℓ, hℓ, hne⟩ := isWhittakerGeneric_iff_exists.1 h
  obtain ⟨w, hw⟩ := DFunLike.exists_ne hne
  obtain ⟨U, hU, hψU⟩ := exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero ρ ψ w
  filter_upwards [hU] with y hy
  simpa using hψU ⟨ℓ, hℓ⟩ 1 (by simpa using hw) ⟨0, NeZero.pos n⟩ y hy

/-- If a smooth representation of `GLₙ₊₁(R)`, `n ≥ 1`, has a nonzero Whittaker functional for `ψ`,
then `ψ` is locally constant. -/
theorem IsWhittakerGeneric.isLocallyConstant_addChar [IsTopologicalAddGroup R] [NoZeroDivisors k]
    [NeZero n] (h : ρ.IsWhittakerGeneric ψ) : IsLocallyConstant ψ :=
  AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero h.eventually_apply_eq_one

/-- If a smooth complex representation of `GLₙ₊₁(R)`, `n ≥ 1`, has a nonzero Whittaker functional
for the character `ψ` with values in the unit circle, then `ψ` is continuous. -/
theorem IsWhittakerGeneric.continuous_addChar [IsTopologicalAddGroup R] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin (n + 1)) R) V} [IsSmooth ρ]
    {ψ : AddChar R Circle} [NeZero n] (h : ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ)) :
    Continuous ψ := by
  refine (IsLocallyConstant.desc ψ Circle.toUnits ?_ fun x y hxy ↦ Circle.ext ?_).continuous
  · simpa only [MonoidHom.coe_compAddChar] using h.isLocallyConstant_addChar
  · simpa using congrArg Units.val hxy

/-- **A smooth generic representation is not finitely generated.** Let `D` be a nondiscrete
topological division ring, `k` a commutative ring without zero divisors, `n ≥ 1` and `ψ ≠ 1`. A
smooth representation of `GLₙ₊₁(D)` over `k` that is generic for `ψ` is not finitely generated as a
`k`-module. In particular, it is infinite-dimensional if `k` is a field. -/
theorem IsWhittakerGeneric.not_moduleFinite {D : Type*} [DivisionRing D] [TopologicalSpace D]
    [ContinuousNeg D] [(𝓝[≠] (0 : D)).NeBot] [NoZeroDivisors k] [NeZero n]
    {ρ : Representation k (GL (Fin (n + 1)) D) V} [IsSmooth ρ] {ψ : AddChar D kˣ}
    (h : ρ.IsWhittakerGeneric ψ) (hψ : ψ ≠ 1) : ¬ Module.Finite k V := fun _ ↦ by
  -- Otherwise the kernel is open, so elementary matrices act trivially and kill the functional.
  have hE := elementarySubgroup_le_of_normal_of_isOpen (IsSmooth.isOpen_ker (ρ := ρ))
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨ℓ, hℓ, hne⟩ := isWhittakerGeneric_iff_exists.1 h
  refine hne (LinearMap.ext fun v ↦ ?_)
  have hv : ρ (transvectionUnit (0 : Fin n).castSucc_lt_succ.ne x) v = v := by
    rw [MonoidHom.mem_ker.1 (hE (transvectionUnit_mem_elementarySubgroup _ x)), one_apply_eq_self]
  simpa using whittakerMap_apply_diagonal_eq_zero ⟨ℓ, hℓ⟩ (t := 1) hv (by simpa using hx)

variable [IsTopologicalRing R]

/-- The Whittaker functions of a smooth representation are locally constant. -/
theorem isLocallyConstant_whittakerMap (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    IsLocallyConstant (whittakerMap ℓ v).val := by
  rw [funext (whittakerMap_apply_apply ℓ v)]
  exact (ρ.isLocallyConstant_orbit v).comp (ℓ : Dual k V)

/-- The Whittaker model of a smooth representation is contained in the smooth induction of `ψ_N`,
the space of the functions `W` with `W (u g) = ψ (∑ᵢ uᵢ,ᵢ₊₁) W(g)` that are invariant under right
translation by some open subgroup. -/
theorem whittakerModel_le_smoothVectors (ℓ : ρ.whittakerFunctionals ψ) :
    whittakerModel ℓ ≤ smoothVectors ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (n + 1)) R).subtype) := by
  rw [whittakerModel_eq_range]
  rintro _ ⟨v, rfl⟩
  exact (whittakerMap ℓ).apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v)

end Smooth

end Ring

/-! ### Irreducible representations over a field -/

section Field

variable {R k V : Type*} [Ring R] [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

/-- **Injectivity of the Whittaker realization**: for an irreducible representation and a nonzero
Whittaker functional, a vector is determined by its Whittaker function. -/
theorem whittakerMap_injective [ρ.IsIrreducible] {ℓ : ρ.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0) :
    Function.Injective (whittakerMap ℓ) :=
  (IsIrreducible.injective_or_eq_zero _).resolve_right (whittakerMap_eq_zero_iff.not.2 hℓ)

/-- **The Whittaker model is a realization of the representation**: for `ρ` irreducible and a
nonzero Whittaker functional `ℓ`, the map `v ↦ W_v` is an isomorphism from `ρ` onto its Whittaker
model. -/
noncomputable def whittakerModelEquiv [ρ.IsIrreducible] (ℓ : ρ.whittakerFunctionals ψ)
    (hℓ : ℓ ≠ 0) : ρ.Equiv (whittakerModel ℓ).toRepresentation :=
  (whittakerMap ℓ).equivOfRange (whittakerMap_injective hℓ) (P := whittakerModel ℓ)
    (by rw [whittakerModel_eq_range, IntertwiningMap.range_toSubmodule])

@[simp]
theorem coe_whittakerModelEquiv_apply [ρ.IsIrreducible] (ℓ : ρ.whittakerFunctionals ψ)
    (hℓ : ℓ ≠ 0) (v : V) :
    (whittakerModelEquiv ℓ hℓ v).val = whittakerMap ℓ v :=
  (whittakerMap ℓ).equivOfRange_apply_coe _ _ v

/-- The inverse of the isomorphism onto the Whittaker model recovers `v` from `W_v`. -/
@[simp]
theorem whittakerModelEquiv_symm_apply [ρ.IsIrreducible] (ℓ : ρ.whittakerFunctionals ψ)
    (hℓ : ℓ ≠ 0) (v : V) : (whittakerModelEquiv ℓ hℓ).symm
      ⟨whittakerMap ℓ v, whittakerMap_mem_whittakerModel ℓ v⟩ = v :=
  (congrArg _ (Subtype.ext (coe_whittakerModelEquiv_apply ℓ hℓ v).symm)).trans
    ((whittakerModelEquiv ℓ hℓ).symm_apply_apply v)

/-- The Whittaker model of an irreducible representation for a nonzero functional is
irreducible. -/
theorem isIrreducible_whittakerModel [hρ : ρ.IsIrreducible] {ℓ : ρ.whittakerFunctionals ψ}
    (hℓ : ℓ ≠ 0) : IsIrreducible (V := (whittakerModel ℓ).toSubmodule)
      (whittakerModel ℓ).toRepresentation :=
  (whittakerModelEquiv ℓ hℓ).isIrreducible hρ

/-- Two irreducible representations with the same Whittaker model, for nonzero functionals, are
equivalent. -/
theorem nonempty_equiv_of_whittakerModel_eq [ρ.IsIrreducible] {V' : Type*} [AddCommGroup V']
    [Module k V'] {ρ' : Representation k (GL (Fin (n + 1)) R) V'} [ρ'.IsIrreducible]
    {ℓ : ρ.whittakerFunctionals ψ} {ℓ' : ρ'.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    (h : whittakerModel ℓ = whittakerModel ℓ') : Nonempty (ρ.Equiv ρ') := by
  have e := whittakerModelEquiv ℓ hℓ
  rw [h] at e
  exact ⟨e.trans (whittakerModelEquiv ℓ' hℓ').symm⟩

/-- Let `ρ` be irreducible and `ℓ ≠ 0`. The functions in the Whittaker model on which a subgroup `H`
acts through a character `χ` by right translation form a space with the same `Module.finrank` as the
vectors of `ρ` on which `H` acts through `χ`. -/
theorem finrank_whittakerModel_inf_weightSpace [ρ.IsIrreducible] {ℓ : ρ.whittakerFunctionals ψ}
    (hℓ : ℓ ≠ 0) (H : Subgroup (GL (Fin (n + 1)) R)) (χ : H →* k) :
    finrank k ↥((whittakerModel ℓ).toSubmodule ⊓
        weightSpace (((ofLinearCharacter (adjacentChar ψ 1)).coind
          (upperUnitriangularGroup (Fin (n + 1)) R).subtype).comp H.subtype) χ) =
      finrank k (weightSpace (ρ.comp H.subtype) χ) := by
  have hinj := whittakerMap_injective hℓ
  have h := ((whittakerMap ℓ).res H.subtype).map_weightSpace
    (by rwa [IntertwiningMap.coe_res]) χ
  rw [IntertwiningMap.toLinearMap_res] at h
  rw [whittakerModel_eq_range, IntertwiningMap.range_toSubmodule, ← h]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-- **The Whittaker model under multiplicity one.** If the Whittaker functionals of `ρ` form a space
of dimension at most one, all nonzero functionals have the same Whittaker model. -/
theorem whittakerModel_eq_of_rank_le_one
    (h : Module.rank k (ρ.whittakerFunctionals ψ) ≤ 1) {ℓ ℓ' : ρ.whittakerFunctionals ψ}
    (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) : whittakerModel ℓ = whittakerModel ℓ' := by
  -- One of the two models contains the other, for any two functionals of which one is nonzero.
  suffices key : ∀ {ℓ ℓ' : ρ.whittakerFunctionals ψ}, ℓ' ≠ 0 →
      whittakerModel ℓ ≤ whittakerModel ℓ' from (key hℓ').antisymm (key hℓ)
  intro ℓ ℓ' hℓ'
  have := Module.Free.of_divisionRing k (ρ.whittakerFunctionals ψ)
  obtain ⟨ℓ₀, h₀⟩ := (rank_le_one_iff (K := k) (V := ρ.whittakerFunctionals ψ)).1 h
  obtain ⟨a, rfl⟩ := h₀ ℓ
  obtain ⟨b, rfl⟩ := h₀ ℓ'
  have hb : b ≠ 0 := fun hb ↦ hℓ' (by rw [hb, zero_smul])
  have : a • ℓ₀ = (a * b⁻¹) • b • ℓ₀ := by rw [smul_smul, inv_mul_cancel_right₀ hb]
  exact this ▸ whittakerModel_smul_le _ _

end Field

end Representation
