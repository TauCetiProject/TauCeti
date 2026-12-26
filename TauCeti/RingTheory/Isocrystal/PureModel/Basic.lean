/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Iterate
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Group.Action.Basic
import TauCeti.Algebra.Module.Lattice.BaseChange
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.Logic.Function.Iterate
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Pure models of Frobenius modules

Let `A₀ → A` be a ring homomorphism, let `ϖ` be a unit of `A`, and let `Φ : M → M` be a semilinear
endomorphism of an `A`-module, for an endomorphism `σ` of `A`. For integers `c` and `d > 0`, a
`(c, d)`-*pure model* of `M` is an `A₀`-submodule `M₀` of `M` that is commensurable with a finitely
generated submodule, whose scalar extension to `A` is `M`, and which `ϖ ^ c Φ ^ d` maps bijectively
onto itself (`LinearMap.IsPureModel`). In the motivating example `R` is a perfect ring of
characteristic `p`, the map `A₀ → A` is `W(R) → W(R)[1/p]`, `ϖ = p`, and `σ` is a power of the Witt
vector Frobenius. This file does not assume that `M` is projective, that `M₀` is finitely generated,
or that `A` is a localization of `A₀` unless it says so.

Here `d` counts iterates of `Φ`. Kedlaya and Liu count powers of the Witt vector Frobenius `φ`: for
a `φ ^ a`-module, that is for `σ = φ ^ a`, their parameters `(c, d)` with `a ∣ d` are `(c, d / a)`
in this file. So a `(c, d)`-pure model in the sense of this file gives slope `c / (a d)` in their
convention, which is `c / d` for `σ = φ`. The Newton slopes of `LinearMap.HasNewtonSlopes` refer to
`Φ`, and `Φ = ϖ σ` has slope `1`. In this normalization the slope is `-c / d` for every `a`: a free
module on `e` with `Φ ^ d e = ϖ ^ (-c) e` has the `(c, d)`-pure model `A₀ e`, if `σ` is injective
and restricts to a surjective endomorphism of `A₀`.

## Main results

* `LinearMap.IsPureModel.of_fg`: boundedness is automatic for a finitely generated submodule.
* `LinearMap.IsPureModel.of_subsingleton`, `LinearMap.IsPureModel.map_linearEquiv`,
  `LinearMap.IsPureModel.pi`: the zero module, transport along isomorphisms, and finite products if
  `ϖ` comes from `A₀`.
* `LinearMap.IsPureModel.frobeniusEquiv`: the semilinear automorphism `ϖ ^ c Φ ^ d` of the model.
* `LinearMap.IsPureModel.span_range_basis`: the span of a finite basis is a pure model if
  `ϖ ^ c Φ ^ d` maps the basis to another basis of its span, for instance to itself, and `σ` is
  injective and restricts to a surjective endomorphism of `A₀`.
* `LinearMap.IsPureModel.zpow_smul`: twisting `Φ` by `ϖ ^ k` replaces `c` by `c - k d`, if
  `σ` fixes `ϖ`.
* `LinearMap.IsPureModel.finite`: a module with a pure model is finitely generated.
* `LinearMap.IsPureModel.bijective`: a module with a pure model has bijective Frobenius, if `σ` is
  an automorphism that restricts to a surjective endomorphism of `A₀`.
* `LinearMap.IsPureModel.bijective_zpow_smul_iterate`,
  `LinearMap.IsPureModel.bijective_of_isLocalizationAway`: `ϖ ^ c Φ ^ d` and `Φ` are bijective on
  the whole module, if `σ` fixes `ϖ` and `A = A₀[1/ϖ]`.
* `LinearMap.IsPureModel.baseChange`: pure models extend along maps of coefficient rings
  `(A₀ → A) → (B₀ → B)`, if the endomorphisms of `A₀` and `B₀` are surjective and the one of `B` is
  bijective.
* `LinearMap.IsPureModel.mul` and `LinearMap.IsPureModel.exists_of_mul`: if `σ` fixes `ϖ`,
  a `(c, d)`-pure model is `(c m, d m)`-pure for `m > 0`. Conversely a `(c m, d m)`-pure model
  is contained in a `(c, d)`-pure one if moreover `A = A₀[1/ϖ]` and `σ` restricts to a surjective
  endomorphism of `A₀`. Then the existence of a `(c, d)`-pure model depends only on `c / d`
  (`LinearMap.IsPureModel.exists_iff_of_mul_eq`).

The relation with Newton slopes is in `TauCeti.RingTheory.Isocrystal.PureModel.Slopes`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §7.3, Definition 7.3.1 and Remark 7.3.2.
-/

public section

open Function Submodule
open scoped Pointwise

namespace LinearMap

variable {A₀ A M N : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A]
  [AddCommGroup M] [Module A₀ M] [Module A M] [IsScalarTower A₀ A M]
  [AddCommGroup N] [Module A₀ N] [Module A N] [IsScalarTower A₀ A N]
  {σ : A →+* A} {Φ : M →ₛₗ[σ] M} {ϖ : Aˣ} {c : ℤ} {d : ℕ} {M₀ : Submodule A₀ M}

/-- Let `Φ` be a `σ`-semilinear endomorphism of an `A`-module `M`, let `A₀ → A` be a ring
homomorphism, and let `ϖ` be a unit of `A`. An `A₀`-submodule `M₀` of `M` is a
**`(c, d)`-pure model** of `M`, for `c ∈ ℤ` and `d > 0`, if

* it is bounded: `ϖ ^ n M₀ ⊆ N₀` and `ϖ ^ n N₀ ⊆ M₀` for a finitely generated submodule `N₀` and
  some `n`;
* `M` is the scalar extension `A ⊗[A₀] M₀`;
* `ϖ ^ c Φ ^ d` restricts to a bijection of `M₀`.

If `σ ^ d` restricts to an automorphism `τ` of `A₀`, the last condition says that `ϖ ^ c Φ ^ d`
restricts to a `τ`-semilinear automorphism of `M₀` (`LinearMap.IsPureModel.frobeniusEquiv`), or
equivalently that its linearization `τ^* M₀ → M₀` is an isomorphism, where `τ^*` is the extension of
scalars along `τ`. There is no condition on the image of `M₀` under `Φ`. A `(0, d)`-pure model is an
*étale model*, and a free or locally free pure model is one for which `M₀` is finite free or finite
locally free over `A₀`.

The number `d` counts iterates of `Φ`. If `σ = φ ^ a` is a power of the Witt vector Frobenius `φ`,
Kedlaya and Liu count powers of `φ` instead: their `(c, d)`-pure models, for `a ∣ d`, are the
`(c, d / a)`-pure models of this definition. -/
structure IsPureModel (Φ : M →ₛₗ[σ] M) (ϖ : Aˣ) (c : ℤ) (d : ℕ) (M₀ : Submodule A₀ M) :
    Prop where
  /-- The exponent of the Frobenius is positive. -/
  pos : 0 < d
  /-- The model is commensurable with a finitely generated submodule. -/
  exists_fg : ∃ N₀ : Submodule A₀ M, N₀.FG ∧
    ∃ n : ℕ, (∀ x ∈ M₀, ϖ ^ n • x ∈ N₀) ∧ ∀ x ∈ N₀, ϖ ^ n • x ∈ M₀
  /-- The ambient module is the scalar extension of the model. -/
  isBaseChange : IsBaseChange A M₀.subtype
  /-- The twisted Frobenius `ϖ ^ c • Φ ^ d` is a bijection of the model. -/
  bijOn : Set.BijOn (ϖ ^ c • Φ^[d]) M₀ M₀

namespace IsPureModel

/-- A finitely generated model is bounded. -/
theorem of_fg (hd : 0 < d) (hfg : M₀.FG) (hM₀ : IsBaseChange A M₀.subtype)
    (h : Set.BijOn (ϖ ^ c • Φ^[d]) M₀ M₀) : Φ.IsPureModel ϖ c d M₀ :=
  ⟨hd, ⟨M₀, hfg, 0, by simp, by simp⟩, hM₀, h⟩

/-- A pure model spans the ambient module. -/
theorem span_eq_top (h : Φ.IsPureModel ϖ c d M₀) : span A (M₀ : Set M) = ⊤ := by
  simpa using h.isBaseChange.span_range_eq_top

/-- A module with a pure model is finitely generated, whether or not the model is. -/
theorem finite (h : Φ.IsPureModel ϖ c d M₀) : Module.Finite A M := by
  obtain ⟨N₀, ⟨T, rfl⟩, n, hn, -⟩ := h.exists_fg
  refine ⟨T, top_unique (h.span_eq_top.ge.trans (span_le.2 fun x hx ↦ ?_))⟩
  have := span_le_restrictScalars A₀ A (T : Set M) (hn x hx)
  simpa [Units.smul_def] using this

/-- On a zero module every submodule is a `(c, d)`-pure model, for all `c` and all `d > 0`. -/
theorem of_subsingleton [Subsingleton M] (hd : 0 < d) : Φ.IsPureModel ϖ c d M₀ :=
  .of_fg hd (by rw [Subsingleton.elim M₀ ⊥]; exact fg_bot)
    (.of_equiv (LinearEquiv.ofSubsingleton _ _) fun _ ↦ Subsingleton.elim _ _)
    (Set.bijOn_of_subsingleton _ _)

/-- Pure models are transported by isomorphisms of Frobenius modules. -/
theorem map_linearEquiv (h : Φ.IsPureModel ϖ c d M₀) {Ψ : N →ₛₗ[σ] N} (e : M ≃ₗ[A] N)
    (he : ∀ x, e (Φ x) = Ψ (e x)) :
    Ψ.IsPureModel ϖ c d (M₀.map (e.restrictScalars A₀ : M →ₗ[A₀] N)) := by
  obtain ⟨N₀, hN₀, n, hn, hn'⟩ := h.exists_fg
  have hΘ : Semiconj e (ϖ ^ c • Φ^[d]) (ϖ ^ c • Ψ^[d]) := fun x ↦ by
    simp [Units.smul_def, (Semiconj.iterate_right he d).eq]
  refine ⟨h.pos, ⟨_, hN₀.map (e.restrictScalars A₀ : M →ₗ[A₀] N), n, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hn x hx, by simp [Units.smul_def]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hn' x hx, by simp [Units.smul_def]⟩
  · refine (IsBaseChange.iff_of_equiv_comm (e.restrictScalars A₀ |>.submoduleMap M₀) e ?_).1
      h.isBaseChange
    ext; simp
  · rw [map_coe]
    exact hΘ.bijOn_image h.bijOn e.injective.injOn

/-- A finite product of `(c, d)`-pure models is `(c, d)`-pure for the product Frobenius, if `ϖ` is
the image of an element of `A₀`. -/
theorem pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A₀ (M i)]
    [∀ i, Module A (M i)] [∀ i, IsScalarTower A₀ A (M i)] {Φ : ∀ i, M i →ₛₗ[σ] M i}
    {Ψ : (∀ i, M i) →ₛₗ[σ] ∀ i, M i} (hΨ : ∀ x i, Ψ x i = Φ i (x i)) {π : A₀}
    (hπ : algebraMap A₀ A π = ϖ) (hd : 0 < d) {M₀ : ∀ i, Submodule A₀ (M i)}
    (h : ∀ i, (Φ i).IsPureModel ϖ c d (M₀ i)) :
    Ψ.IsPureModel ϖ c d (Submodule.pi Set.univ M₀) := by
  choose N₀ hN₀ n hn hn' using fun i ↦ (h i).exists_fg
  obtain ⟨k, hk⟩ := Finite.exists_le n
  have hk' (i : ι) {N : Submodule A₀ (M i)} {x : M i} (hx : ϖ ^ n i • x ∈ N) : ϖ ^ k • x ∈ N := by
    have hx' : x ∈ ϖ ^ (-n i : ℤ) • N :=
      mem_pointwise_smul_iff_inv_smul_mem.2 (by simpa using hx)
    simpa using mem_pointwise_smul_iff_inv_smul_mem.1
      (zpow_smul_le_zpow_smul hπ.symm (neg_le_neg (Nat.cast_le.2 (hk i))) N hx')
  have hΘ (x : ∀ i, M i) (i : ι) : (ϖ ^ c • Ψ^[d]) x i = (ϖ ^ c • (Φ i)^[d]) (x i) := by
    have : Semiconj (fun x : ∀ i, M i ↦ x i) Ψ (Φ i) := fun x ↦ hΨ x i
    simp [(this.iterate_right d).eq x]
  refine ⟨hd, ⟨_, Submodule.fg_pi hN₀, k, fun x hx i _ ↦ ?_, fun x hx i _ ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply]
    exact hk' i (hn i _ (hx i trivial))
  · rw [Pi.smul_apply]
    exact hk' i (hn' i _ (hx i trivial))
  · convert (IsBaseChange.pi _ fun i ↦ (h i).isBaseChange).comp_equiv (Submodule.piEquiv M₀) _
    ext
    simp
  · exact fun x hx i _ ↦ hΘ x i ▸ (h i).bijOn.mapsTo (hx i trivial)
  · exact fun x hx y hy hxy ↦ funext fun i ↦ (h i).bijOn.injOn (hx i trivial) (hy i trivial) <| by
      rw [← hΘ, ← hΘ, hxy]
  · intro y hy
    choose x hx hxy using fun i ↦ (h i).bijOn.surjOn (hy i trivial)
    exact ⟨x, fun i _ ↦ hx i, funext fun i ↦ (hΘ x i).trans (hxy i)⟩

/-- If `σ` fixes `ϖ`, a `(c, d)`-pure model is `(c * m, d * m)`-pure for all `m > 0`. -/
theorem mul (h : Φ.IsPureModel ϖ c d M₀) (hσϖ : σ ϖ = ϖ) {m : ℕ} (hm : 0 < m) :
    Φ.IsPureModel ϖ (c * m) (d * m) M₀ where
  pos := Nat.mul_pos h.pos hm
  exists_fg := h.exists_fg
  isBaseChange := h.isBaseChange
  bijOn := by
    rw [← iterate_zpow_smul_iterate Φ hσϖ]
    exact h.bijOn.iterate m

/-- Twisting the Frobenius by `ϖ ^ k` turns `(c, d)`-pure models into `(c - k * d, d)`-pure models,
if `σ` fixes `ϖ`. -/
theorem zpow_smul (h : Φ.IsPureModel ϖ c d M₀) (hσϖ : σ ϖ = ϖ) (k : ℤ) :
    (ϖ ^ k • Φ).IsPureModel ϖ (c - k * d) d M₀ where
  pos := h.pos
  exists_fg := h.exists_fg
  isBaseChange := h.isBaseChange
  bijOn := by
    have := iterate_zpow_smul_iterate Φ hσϖ k 1 d
    rw [iterate_one, one_mul] at this
    rw [LinearMap.coe_smul, this, smul_smul, ← zpow_add, sub_add_cancel]
    exact h.bijOn

/-- The `A₀`-span of a finite basis is a pure model if the twisted Frobenius maps the basis to
another basis with the same span, and `σ` is injective and restricts to a surjective endomorphism of
`A₀`. -/
theorem span_range_basis {ι : Type*} [Finite ι] {σ₀ : A₀ →+* A₀}
    (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a)) (hσi : Injective σ)
    (hσ₀ : Surjective σ₀) (hd : 0 < d) (e e' : Module.Basis ι A M)
    (hee' : span A₀ (Set.range e') = span A₀ (Set.range e))
    (he : ∀ i, ϖ ^ c • Φ^[d] (e i) = e' i) :
    Φ.IsPureModel ϖ c d (span A₀ (Set.range e)) := by
  have hσ' := RingHom.pow_apply_algebraMap hσ d
  let Θ : M →ₛₗ[σ ^ d] M := ϖ ^ c • Φ.semilinearIterate (RingHom.coe_pow σ d).symm
  have hΘ : ⇑Θ = ϖ ^ c • Φ^[d] := by simp [Θ]
  have hΘe (i : ι) : Θ (e i) = e' i := by simp [hΘ, he]
  have : RingHomSurjective (σ₀ ^ d) := ⟨by rw [RingHom.coe_pow]; exact hσ₀.iterate d⟩
  refine .of_fg hd (fg_span (Set.finite_range e)) e.isBaseChange_span (hΘ ▸ ?_)
  have hσd : Injective (σ ^ d) := by rw [RingHom.coe_pow]; exact hσi.iterate d
  have hrepr (z : M) (i : ι) : e'.repr (Θ z) i = (σ ^ d) (e.repr z i) := by
    rw [repr_apply_of_forall_apply_eq_smul (b := e) (a := 1) (by simp [hΘe]), Pi.one_apply, mul_one]
  have hinj : Injective Θ := fun x y hxy ↦ e.ext_elem fun i ↦ hσd <| by
    rw [← hrepr, ← hrepr, hxy]
  have himage : Θ '' span A₀ (Set.range e) = span A₀ (Set.range e) := by
    rw [← Θ.coe_restrictScalarsₛₗ hσ', ← map_coe, map_span, ← Set.range_comp,
      show Θ.restrictScalarsₛₗ hσ' ∘ e = e' from funext <| by simpa using hΘe, hee']
  simpa only [himage] using hinj.bijOn_image (s := span A₀ (Set.range e))

section Automorphism

/-- The twisted Frobenius `ϖ ^ c • Φ ^ d` of a pure model, as a bijective semilinear map of the
model for the automorphism `τ` of `A₀` that `σ ^ d` restricts to. This is the semilinear form of the
isomorphism `τ^* M₀ ≅ M₀` that `ϖ ^ c • Φ ^ d` induces, where `τ^*` is the extension of scalars
along `τ`. -/
noncomputable def frobeniusEquiv (h : Φ.IsPureModel ϖ c d M₀) {τ τ' : A₀ →+* A₀}
    [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (hτ : ∀ a, σ^[d] (algebraMap A₀ A a) = algebraMap A₀ A (τ a)) : M₀ ≃ₛₗ[τ] M₀ :=
  let Θ : M →ₛₗ[τ] M :=
    (ϖ ^ c • Φ.semilinearIterate (RingHom.coe_pow σ d).symm).restrictScalarsₛₗ (by simpa using hτ)
  have hΘ : Set.BijOn Θ M₀ M₀ := by simpa [Θ] using h.bijOn
  .ofBijective (Θ.restrict fun _ hx ↦ hΘ.mapsTo hx) ((bijective_restrict_iff _).2 hΘ)

/-- The automorphism `IsPureModel.frobeniusEquiv` is the restriction of `ϖ ^ c • Φ ^ d`. -/
@[simp]
theorem coe_frobeniusEquiv_apply (h : Φ.IsPureModel ϖ c d M₀) {τ τ' : A₀ →+* A₀}
    [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (hτ : ∀ a, σ^[d] (algebraMap A₀ A a) = algebraMap A₀ A (τ a)) (x : M₀) :
    (h.frobeniusEquiv hτ x : M) = ϖ ^ c • Φ^[d] x := by
  simp [frobeniusEquiv]

/-- A Frobenius module with a pure model has bijective Frobenius, if `σ` is an automorphism of `A`
that restricts to a surjective endomorphism of `A₀`. -/
protected theorem bijective (h : Φ.IsPureModel ϖ c d M₀) {σ₀ : A₀ →+* A₀}
    (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a)) (hσb : Bijective σ)
    (hσ₀ : Surjective σ₀) : Bijective Φ := by
  obtain ⟨τ, hτσ⟩ : ∃ τ : A ≃+* A, ∀ a, τ a = (σ ^ d) a :=
    ⟨.ofBijective (σ ^ d) (by rw [RingHom.coe_pow]; exact hσb.iterate d),
      RingEquiv.ofBijective_apply _ _⟩
  have hτ : σ^[d] = (τ : A →+* A) := funext fun a ↦ by
    rw [RingHom.coe_coe, hτσ, RingHom.coe_pow]
  let Θ : M →ₛₗ[(τ : A →+* A)] M := ϖ ^ c • Φ.semilinearIterate hτ
  have hΘ : ⇑Θ = ϖ ^ c • Φ^[d] := by simp [Θ]
  have hτ₀ : ∀ a, (τ : A →+* A) (algebraMap A₀ A a) = algebraMap A₀ A ((σ₀ ^ d) a) :=
    fun a ↦ by rw [RingHom.coe_coe, hτσ, RingHom.pow_apply_algebraMap hσ]
  have hbij : Set.BijOn (Θ.restrictScalarsₛₗ hτ₀) M₀ M₀ := by simpa [hΘ] using h.bijOn
  have := h.isBaseChange.bijective_of_bijective h.isBaseChange
    (by rw [RingHom.coe_pow]; exact hσ₀.iterate d) hτ₀
    ((bijective_restrict_iff fun _ hx ↦ hbij.mapsTo hx).2 hbij) (Θ := Θ) (fun x ↦ by simp)
  exact .of_smul_iterate h.pos.ne' (hΘ ▸ this)

/-- **Base change of pure models.** Let `A₀ → A` and `B₀ → B` be coefficient rings with compatible
endomorphisms, surjective on `A₀` and `B₀` and bijective on `B`, and let `N` be the scalar extension
of `M` to `B`, with the Frobenius that extends the one of `M`. Then the `B₀`-span of the image of a
`(c, d)`-pure model of `M` is a `(c, d)`-pure model of `N`. No flatness is needed. -/
theorem baseChange {B₀ B : Type*} [CommRing B₀] [CommRing B] [Algebra A₀ B₀] [Algebra B₀ B]
    [Algebra A B] [Algebra A₀ B] [IsScalarTower A₀ A B] [IsScalarTower A₀ B₀ B]
    [Module B₀ N] [Module B N] [IsScalarTower A₀ B₀ N] [IsScalarTower A B N]
    [IsScalarTower B₀ B N] [IsScalarTower A₀ B N]
    (h : Φ.IsPureModel ϖ c d M₀) {σ₀ : A₀ →+* A₀} {τ₀ : B₀ →+* B₀} {τ : B →+* B}
    (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a))
    (hτ : ∀ a, τ (algebraMap A B a) = algebraMap A B (σ a))
    (hτ' : ∀ b, τ (algebraMap B₀ B b) = algebraMap B₀ B (τ₀ b))
    (hσ₀ : Surjective σ₀) (hτ₀ : Surjective τ₀) (hτb : Bijective τ)
    {f : M →ₗ[A] N} (hf : IsBaseChange B f) {Ψ : N →ₛₗ[τ] N} (hΨ : ∀ x, Ψ (f x) = f (Φ x)) :
    Ψ.IsPureModel (Units.map (algebraMap A B) ϖ) c d (span B₀ (f '' (M₀ : Set M))) := by
  have hsmul (u : Aˣ) (x : M) : Units.map (algebraMap A B : A →* B) u • f x = f (u • x) := by
    simp [Units.smul_def]
  have hspan {P Q : Submodule A₀ M} {n : ℕ} (hPQ : ∀ x ∈ P, ϖ ^ n • x ∈ Q) :
      ∀ y ∈ span B₀ (f '' (P : Set M)),
        Units.map (algebraMap A B : A →* B) ϖ ^ n • y ∈ span B₀ (f '' (Q : Set M)) := by
    intro y hy
    rw [← DistribSMul.toLinearMap_apply B₀]
    refine (image_span_subset _ _ _).2 ?_ (Set.mem_image_of_mem _ hy)
    rintro _ ⟨x, hx, rfl⟩
    exact subset_span ⟨_, hPQ x hx, by rw [DistribSMul.toLinearMap_apply, ← hsmul, map_pow]⟩
  obtain ⟨N₀, ⟨T, rfl⟩, n, hn, hn'⟩ := h.exists_fg
  refine ⟨h.pos, ⟨_, ?_, n, hspan hn, hspan hn'⟩, hf.subtype_span_image h.isBaseChange, ?_⟩
  · rw [← f.coe_restrictScalars A₀, span_image_span]
    exact fg_span (T.finite_toSet.image f)
  · obtain ⟨κ, hκτ⟩ : ∃ κ : B ≃+* B, ∀ b, κ b = (τ ^ d) b :=
      ⟨.ofBijective (τ ^ d) (by rw [RingHom.coe_pow]; exact hτb.iterate d),
        RingEquiv.ofBijective_apply _ _⟩
    have : RingHomSurjective (τ₀ ^ d) := ⟨by rw [RingHom.coe_pow]; exact hτ₀.iterate d⟩
    have hκ : τ^[d] = (κ : B →+* B) := funext fun b ↦ by
      rw [RingHom.coe_coe, hκτ, RingHom.coe_pow]
    let Θ : M →ₛₗ[σ ^ d] M := ϖ ^ c • Φ.semilinearIterate (RingHom.coe_pow σ d).symm
    let Ξ : N →ₛₗ[(κ : B →+* B)] N :=
      Units.map (algebraMap A B : A →* B) ϖ ^ c • Ψ.semilinearIterate hκ
    have hΘ : ⇑Θ = ϖ ^ c • Φ^[d] := by simp [Θ]
    have hΞ : ⇑Ξ = Units.map (algebraMap A B : A →* B) ϖ ^ c • Ψ^[d] := by simp [Ξ]
    rw [← hΞ]
    refine hf.bijOn_span_image h.isBaseChange (ρ := σ₀ ^ d)
      (by rw [RingHom.coe_pow]; exact hσ₀.iterate d) (τ := κ) (σ := σ ^ d)
      (RingHom.pow_apply_algebraMap hσ d)
      (fun a ↦ by rw [hκτ, RingHom.pow_apply_algebraMap hτ])
      (fun b ↦ by rw [hκτ, RingHom.pow_apply_algebraMap hτ']) (θ := Θ) (fun x ↦ ?_) (hΘ ▸ h.bijOn)
    have hit : Ψ^[d] (f x) = f (Φ^[d] x) :=
      ((Semiconj.iterate_right (f := f) (fun x ↦ (hΨ x).symm) d).eq x).symm
    rw [hΞ, hΘ, Pi.smul_apply, Pi.smul_apply, hit, ← hsmul, map_zpow]

end Automorphism

section Localization

variable {π : A₀}

/-- If `A` is the localization of `A₀` away from `π` and `ϖ` is the image of `π`, every vector of
the ambient module has a multiple by a power of `ϖ` in a given pure model. -/
theorem exists_pow_smul_mem (h : Φ.IsPureModel ϖ c d M₀) [IsLocalization.Away π A]
    (hπ : algebraMap A₀ A π = ϖ) (x : M) : ∃ n : ℕ, ϖ ^ n • x ∈ M₀ := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (span_eq_top_iff_forall_exists_smul_mem (F := A)
    (Submonoid.powers π)).1 h.span_eq_top x
  exact ⟨n, by
    rwa [Units.smul_def, Units.val_pow_eq_pow_val, ← hπ, ← map_pow, algebraMap_smul]⟩

/-- If `A` is the localization of `A₀` away from `π`, `ϖ` is the image of `π`, and `σ` fixes `ϖ`,
the twisted Frobenius `ϖ ^ c • Φ ^ d` of a `(c, d)`-pure model is bijective on the whole module. -/
theorem bijective_zpow_smul_iterate (h : Φ.IsPureModel ϖ c d M₀) [IsLocalization.Away π A]
    (hπ : algebraMap A₀ A π = ϖ) (hσϖ : σ ϖ = ϖ) : Bijective (ϖ ^ c • Φ^[d]) := by
  let Θ : M →ₛₗ[σ ^ d] M := ϖ ^ c • Φ.semilinearIterate (RingHom.coe_pow σ d).symm
  have hΘc : ⇑Θ = ϖ ^ c • Φ^[d] := by simp [Θ]
  have hΘ (n : ℕ) (x : M) : Θ (ϖ ^ n • x) = ϖ ^ n • Θ x := by
    simp only [hΘc, Pi.smul_apply, ← zpow_natCast ϖ n, iterate_map_zpow_smul Φ hσϖ]
    exact smul_comm _ _ _
  have hbij : Set.BijOn Θ M₀ M₀ := hΘc ▸ h.bijOn
  rw [← hΘc]
  refine ⟨(injective_iff_map_eq_zero Θ).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_pow_smul_mem hπ x
    exact (smul_eq_zero_iff_eq (ϖ ^ n)).1 <| hbij.injOn hn M₀.zero_mem <| by
      rw [hΘ, hx, smul_zero, map_zero]
  · obtain ⟨n, hn⟩ := h.exists_pow_smul_mem hπ y
    obtain ⟨x, -, hx⟩ := hbij.surjOn hn
    exact ⟨(ϖ ^ n)⁻¹ • x, (MulAction.injective (ϖ ^ n)) <| by simp [← hΘ, hx]⟩

/-- If `A` is the localization of `A₀` away from `π` and `ϖ` is the image of `π`, a Frobenius module
with a pure model has bijective Frobenius if `σ` fixes `ϖ`, whether or not `σ` is an automorphism.
-/
theorem bijective_of_isLocalizationAway (h : Φ.IsPureModel ϖ c d M₀)
    [IsLocalization.Away π A] (hπ : algebraMap A₀ A π = ϖ) (hσϖ : σ ϖ = ϖ) : Bijective Φ :=
  .of_smul_iterate h.pos.ne' (h.bijective_zpow_smul_iterate hπ hσϖ)

/-- **Dividing the parameters of a pure model.** Suppose that `σ` fixes `ϖ` and restricts to a
surjective endomorphism of `A₀`. If `A` is the localization of `A₀` away from `π` and `ϖ` is the
image of `π`, a `(c * m, d * m)`-pure model `M₀` is contained in a `(c, d)`-pure model, which can be
chosen finitely generated if `M₀` is. -/
theorem exists_of_mul {m : ℕ} (h : Φ.IsPureModel ϖ (c * m) (d * m) M₀)
    [IsLocalization.Away π A] (hπ : algebraMap A₀ A π = ϖ) (hσϖ : σ ϖ = ϖ) {σ₀ : A₀ →+* A₀}
    (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a)) (hσ₀ : Surjective σ₀) :
    ∃ M₁ : Submodule A₀ M, M₀ ≤ M₁ ∧ Φ.IsPureModel ϖ c d M₁ ∧ (M₀.FG → M₁.FG) := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left h.pos
  have hsurj (n : ℕ) : RingHomSurjective (σ₀ ^ n) := ⟨by rw [RingHom.coe_pow]; exact hσ₀.iterate n⟩
  let Θ (j : ℕ) : M →ₛₗ[σ₀ ^ (d * j)] M :=
    (ϖ ^ (c * j) • Φ.semilinearIterate (RingHom.coe_pow σ (d * j)).symm).restrictScalarsₛₗ
      (RingHom.pow_apply_algebraMap hσ (d * j))
  have hΘ' (j : ℕ) : ⇑(Θ j) = ϖ ^ (c * j) • Φ^[d * j] := by simp [Θ]
  have hΘ (j : ℕ) : ⇑(Θ j) = (ϖ ^ c • Φ^[d])^[j] := by
    rw [hΘ', iterate_zpow_smul_iterate Φ hσϖ]
  -- `Θ ^ m` maps `M₀` onto itself, so the images `Θ ^ j M₀` are periodic in `j`.
  have himage : (ϖ ^ c • Φ^[d])^[m] '' M₀ = M₀ := by
    rw [iterate_zpow_smul_iterate Φ hσϖ]; exact h.bijOn.image_eq
  have hperiod (j : ℕ) : M₀.map (Θ (j + m)) = M₀.map (Θ j) := SetLike.coe_injective <| by
    rw [map_coe, map_coe, hΘ, hΘ, iterate_add, Set.image_comp, himage]
  have hmod (j : ℕ) : M₀.map (Θ j) = M₀.map (Θ (j % m)) :=
    (Function.Periodic.map_mod_nat (f := fun j ↦ M₀.map (Θ j)) hperiod j).symm
  have hiSup : ⨆ j, M₀.map (Θ j) = ⨆ j : Fin m, M₀.map (Θ j) :=
    le_antisymm (iSup_le fun j ↦ hmod j ▸ le_iSup (fun j : Fin m ↦ M₀.map (Θ j))
      ⟨_, Nat.mod_lt j hm⟩) (iSup_le fun j ↦ le_iSup (fun j ↦ M₀.map (Θ j)) j)
  have hM₀ : M₀ ≤ ⨆ j, M₀.map (Θ j) := le_iSup_of_le 0 fun x hx ↦ ⟨x, hx, by simp [hΘ]⟩
  obtain ⟨N₀, hN₀, n, hn, hn'⟩ := h.exists_fg
  let g : M →ₗ[A₀] M := DistribSMul.toLinearMap A₀ M (ϖ ^ n)
  have hle {P Q : Submodule A₀ M} : P ≤ Q.comap g ↔ ∀ x ∈ P, ϖ ^ n • x ∈ Q := by
    simp [IsMemLE.le_iff_mem_imp_mem, g]
  have hcomm (j : Fin m) (x : M) : Θ j (g x) = g (Θ j x) := by
    simp only [g, DistribSMul.toLinearMap_apply, hΘ', Pi.smul_apply, ← zpow_natCast ϖ n,
      iterate_map_zpow_smul Φ hσϖ, smul_comm (ϖ ^ (n : ℤ))]
  -- The model is the sum of the images of `M₀` under the powers of `ϖ ^ c • Φ ^ d`.
  refine ⟨⨆ j, M₀.map (Θ j), hM₀, ⟨Nat.pos_of_mul_pos_right h.pos, ?_, ?_, ?_⟩, fun hfg ↦ ?_⟩
  · rw [hiSup]
    exact ⟨⨆ j : Fin m, N₀.map (Θ j), fg_iSup _ fun j ↦ hN₀.map (Θ j), n,
      hle.1 (iSup_map_le_comap_iSup_map (hle.2 hn) hcomm),
      hle.1 (iSup_map_le_comap_iSup_map (hle.2 hn') hcomm)⟩
  · exact isBaseChange_subtype_of_span_eq_top _ (Submonoid.powers π)
      (top_unique (h.span_eq_top.ge.trans (span_mono hM₀)))
  · have hinj : Injective (ϖ ^ c • Φ^[d]) := .of_iterate hm.ne' <| by
      rw [iterate_zpow_smul_iterate Φ hσϖ]
      exact (h.bijective_zpow_smul_iterate hπ hσϖ).injective
    have : (ϖ ^ c • Φ^[d]) '' ↑(⨆ j, M₀.map (Θ j)) = (↑(⨆ j, M₀.map (Θ j)) : Set M) := by
      have h1 : ϖ ^ c • Φ^[d] = Θ 1 := by simp [hΘ]
      rw [h1, ← map_coe, Submodule.map_iSup]
      have hsucc (j : ℕ) : (M₀.map (Θ j)).map (Θ 1) = M₀.map (Θ (j + 1)) :=
        SetLike.coe_injective <| by
          rw [map_coe, map_coe, map_coe, hΘ, hΘ, hΘ, ← Set.image_comp, ← iterate_add, add_comm]
      simp only [hsucc]
      refine congrArg _ (le_antisymm (iSup_le fun j ↦ le_iSup (fun j ↦ M₀.map (Θ j)) (j + 1))
        (iSup_le fun j ↦ le_iSup_of_le (j + m - 1) ?_))
      rw [Nat.sub_add_cancel (by omega), hperiod]
    simpa only [this] using hinj.bijOn_image (s := (↑(⨆ j, M₀.map (Θ j)) : Set M))
  · rw [hiSup]
    exact fg_iSup _ fun j ↦ hfg.map (Θ j)

/-- If `A` is the localization of `A₀` away from `π`, `ϖ` is the image of `π`, and `σ` fixes `ϖ` and
restricts to a surjective endomorphism of `A₀`, the existence of a `(c, d)`-pure model depends only
on the fraction `c / d`. -/
theorem exists_iff_of_mul_eq [IsLocalization.Away π A] (hπ : algebraMap A₀ A π = ϖ)
    (hσϖ : σ ϖ = ϖ) {σ₀ : A₀ →+* A₀} (hσ : ∀ a, σ (algebraMap A₀ A a) = algebraMap A₀ A (σ₀ a))
    (hσ₀ : Surjective σ₀) {c' : ℤ} {d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (hcd : c * d' = c' * d) :
    (∃ M₀ : Submodule A₀ M, Φ.IsPureModel ϖ c d M₀) ↔
      ∃ M₀ : Submodule A₀ M, Φ.IsPureModel ϖ c' d' M₀ := by
  have key {c c' : ℤ} {d d' : ℕ} (hd' : 0 < d') (hcd : c * d' = c' * d) :
      (∃ M₀ : Submodule A₀ M, Φ.IsPureModel ϖ c d M₀) →
        ∃ M₀ : Submodule A₀ M, Φ.IsPureModel ϖ c' d' M₀ := fun ⟨M₀, h⟩ ↦ by
    have := h.mul hσϖ hd'
    rw [hcd, mul_comm d] at this
    obtain ⟨M₁, -, h₁, -⟩ := this.exists_of_mul hπ hσϖ hσ hσ₀
    exact ⟨M₁, h₁⟩
  exact ⟨key hd' hcd, key hd hcd.symm⟩

end Localization

end IsPureModel

end LinearMap
