/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Regular functions with values in a module

Let `A` be an algebra over a commutative semiring `R`, and let `p : X → (A →ₐ[R] R)` be a family of
`R`-points of `A`. An element `a` of `A` is a function `x ↦ p x a` on `X`. More generally, for an
`R`-module `V` and a submodule `W`, an element `∑ aᵢ ⊗ wᵢ` of `A ⊗ W` is a function
`x ↦ ∑ p x aᵢ • wᵢ` from `X` to `V`. These functions form a submodule `regularFunctions p W` of
`X → V`: the **regular functions** with values in `W`.

For `X = G(R)` the group of points of an affine group over `R` acting linearly on `V`, regularity of
the orbit maps `g ↦ g • v` says that the action has regular matrix coefficients.

Regular functions are closed under the operations which are bilinear in their values
(`TauCeti.map₂_mem_regularFunctions`), and they take equal values at two elements of `X` giving the
same point of `A` (`TauCeti.eq_of_mem_regularFunctions`).

## Main definitions

* `TauCeti.regularFunctions p W`: the submodule of regular functions with values in `W`.

## Main results

* `TauCeti.mem_regularFunctions_iff`: a function is regular with values in `W` exactly when it is
  given by an element of `A ⊗ W`.
* `TauCeti.mem_regularFunctions_top_iff`: the scalar regular functions are given by the elements of
  `A`.
* `TauCeti.map₂_mem_regularFunctions`: closure under bilinear maps.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A X V V' V'' : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V'] [AddCommMonoid V''] [Module R V'']

/-- The **regular functions** on `X` with values in the submodule `W` of `V`, for a family
`p : X → (A →ₐ[R] R)` of points of `A`: the span of the functions `x ↦ p x a • w` with `a ∈ A` and
`w ∈ W`. -/
def regularFunctions (p : X → A →ₐ[R] R) (W : Submodule R V) : Submodule R (X → V) :=
  Submodule.span R {F | ∃ a : A, ∃ w ∈ W, F = fun x ↦ p x a • w}

/-- The regular functions are the span of the functions `x ↦ p x a • w` with `a ∈ A` and `w ∈ W`. -/
theorem regularFunctions_def (p : X → A →ₐ[R] R) (W : Submodule R V) :
    regularFunctions p W = Submodule.span R {F | ∃ a : A, ∃ w ∈ W, F = fun x ↦ p x a • w} := (rfl)

variable {p : X → A →ₐ[R] R} {W : Submodule R V} {W' : Submodule R V'} {W'' : Submodule R V''}

/-- The function `x ↦ p x a • w` is regular. -/
theorem smul_const_mem_regularFunctions (a : A) {w : V} (hw : w ∈ W) :
    (fun x ↦ p x a • w) ∈ regularFunctions p W :=
  Submodule.subset_span ⟨a, w, hw, rfl⟩

/-- A constant function is regular. -/
theorem const_mem_regularFunctions {w : V} (hw : w ∈ W) :
    (fun _ ↦ w) ∈ regularFunctions p W := by
  simpa using smul_const_mem_regularFunctions (p := p) 1 hw

/-- A function is regular with values in `W` exactly when it is given by an element of `A ⊗ W`. -/
theorem mem_regularFunctions_iff {F : X → V} :
    F ∈ regularFunctions p W ↔ ∃ c : A ⊗[R] W, ∀ x,
      F x = TensorProduct.lid R V (TensorProduct.map (p x).toLinearMap W.subtype c) := by
  constructor
  · intro hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨a, w, hw, rfl⟩ := hF
      exact ⟨a ⊗ₜ ⟨w, hw⟩, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add F G _ _ hF hG =>
      obtain ⟨c, hc⟩ := hF
      obtain ⟨d, hd⟩ := hG
      exact ⟨c + d, by simp [hc, hd]⟩
    | smul r F _ hF =>
      obtain ⟨c, hc⟩ := hF
      exact ⟨r • c, by simp [hc]⟩
  · rintro ⟨c, hc⟩
    rw [funext hc]
    clear hc
    induction c using TensorProduct.inductionOn with
    | tmul a w => simpa using smul_const_mem_regularFunctions a w.property
    | add c d hc hd =>
      simp only [map_add]
      exact add_mem hc hd

/-- The scalar regular functions are the functions `x ↦ p x a` given by the elements of `A`. -/
theorem mem_regularFunctions_top_iff {f : X → R} :
    f ∈ regularFunctions p (⊤ : Submodule R R) ↔ ∃ a : A, ∀ x, f x = p x a := by
  refine ⟨fun hf ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, r, -, rfl⟩ := hf
      exact ⟨r • a, fun x ↦ by simp [mul_comm]⟩
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul r f _ hf =>
      obtain ⟨a, ha⟩ := hf
      exact ⟨r • a, by simp [ha]⟩
  · obtain rfl : f = fun x ↦ _ := funext ha
    simpa using smul_const_mem_regularFunctions (p := p) a (Submodule.mem_top (x := (1 : R)))

/-- The values of a regular function with values in `W` lie in `W`. -/
theorem apply_mem_of_mem_regularFunctions {F : X → V} (hF : F ∈ regularFunctions p W) (x : X) :
    F x ∈ W := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨a, w, hw, rfl⟩ := hF
    exact W.smul_mem _ hw
  | zero => exact zero_mem W
  | add F G _ _ hF hG => exact add_mem hF hG
  | smul r F _ hF => exact W.smul_mem r hF

/-- A finite sum of regular functions is regular. -/
theorem sum_mem_regularFunctions {ι : Type*} {s : Finset ι} {F : ι → X → V}
    (hF : ∀ i ∈ s, F i ∈ regularFunctions p W) :
    (fun x ↦ ∑ i ∈ s, F i x) ∈ regularFunctions p W := by
  simpa only [← Finset.sum_fn] using sum_mem hF

/-- **A regular function factors through the points of `A`**: it takes equal values at two elements
of `X` with the same point. -/
theorem eq_of_mem_regularFunctions {F : X → V} (hF : F ∈ regularFunctions p W) {x y : X}
    (h : p x = p y) : F x = F y := by
  obtain ⟨c, hc⟩ := mem_regularFunctions_iff.1 hF
  rw [hc, hc, h]

/-- Regular functions pull back along maps of the sets indexing the points. -/
theorem comp_mem_regularFunctions {Y : Type*} (f : Y → X) {F : X → V}
    (hF : F ∈ regularFunctions p W) :
    (fun y ↦ F (f y)) ∈ regularFunctions (fun y ↦ p (f y)) W := by
  obtain ⟨c, hc⟩ := mem_regularFunctions_iff.1 hF
  exact mem_regularFunctions_iff.2 ⟨c, fun y ↦ hc (f y)⟩

/-- **Regular functions are closed under bilinear maps.** If `B` maps `W × W'` into `W''` and `F`
and `G` are regular with values in `W` and `W'`, then `x ↦ B (F x) (G x)` is regular with values in
`W''`. -/
theorem map₂_mem_regularFunctions (B : V →ₗ[R] V' →ₗ[R] V'')
    (hB : ∀ v ∈ W, ∀ v' ∈ W', B v v' ∈ W'') {F : X → V} {G : X → V'}
    (hF : F ∈ regularFunctions p W) (hG : G ∈ regularFunctions p W') :
    (fun x ↦ B (F x) (G x)) ∈ regularFunctions p W'' := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (regularFunctions p W'') _ _
    (LinearMap.mk₂ R (fun (F : X → V) (G : X → V') x ↦ B (F x) (G x)) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) fun _ _ _ ↦ by ext; simp) ?_ F G hF hG
  rintro _ ⟨a, w, hw, rfl⟩ _ ⟨b, w', hw', rfl⟩
  simpa [mul_smul] using smul_const_mem_regularFunctions (p := p) (b * a) (hB w hw w' hw')

/-- Regular functions are closed under linear maps of the values. -/
theorem map_mem_regularFunctions (f : V →ₗ[R] V') (hf : ∀ v ∈ W, f v ∈ W') {F : X → V}
    (hF : F ∈ regularFunctions p W) : (fun x ↦ f (F x)) ∈ regularFunctions p W' := by
  simpa using map₂_mem_regularFunctions (W := (⊤ : Submodule R R)) (.toSpanSingleton R _ f)
    (fun r _ v hv ↦ by simpa using W'.smul_mem r (hf v hv))
    (const_mem_regularFunctions (Submodule.mem_top (x := 1))) hF

/-- Regular functions with values in `W` are regular with values in any larger submodule. -/
theorem regularFunctions_mono (p : X → A →ₐ[R] R) :
    Monotone (regularFunctions p : Submodule R V → Submodule R (X → V)) := fun _ _ h _ hF ↦
  map_mem_regularFunctions .id (fun _ hv ↦ h hv) hF

/-- The product of a scalar regular function and a regular function is regular. -/
theorem smul_mem_regularFunctions {f : X → R} {F : X → V}
    (hf : f ∈ regularFunctions p (⊤ : Submodule R R)) (hF : F ∈ regularFunctions p W) :
    (fun x ↦ f x • F x) ∈ regularFunctions p W :=
  map₂_mem_regularFunctions (LinearMap.lsmul R V) (fun r _ _ hv ↦ W.smul_mem r hv) hf hF

end TauCeti
