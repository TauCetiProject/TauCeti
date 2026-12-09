/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DisplayFrame.Relative.Window

/-!
# The dual window

Let `(S, I, σ, σ₁)` be an `O`-frame with frame constant `θ`, and `(P, Q, F, F₁)` a window over it
(`TauCeti.RelativeDisplayFrame.Window`). Its *dual window*
(`TauCeti.RelativeDisplayFrame.Window.dual`) is `(P^∨, Q^∨, F^∨, F₁^∨)` with `P^∨ = Hom_S(P, S)`
and `Q^∨ = {φ ∈ P^∨ | φ Q ⊆ I}` (`Submodule.dualToIdeal`). Its operators are determined by the
requirement that the evaluation pairing `P^∨ × P → S` be a bilinear form of windows with values in
the frame `(S, I, σ, σ₁)`:
`F₁^∨ ψ (F₁ x) = σ₁ (ψ x)` for `ψ ∈ Q^∨` and `x ∈ Q`, which forces

* `F₁^∨ ψ (F y) = σ (ψ y)` for `y ∈ P`,
* `F^∨ φ (F₁ x) = σ (φ x)` and `F^∨ φ (F y) = θ σ (φ y)` for `φ ∈ P^∨`.

These values define `F₁^∨ ψ` and `F^∨ φ` because a linear map out of `P` is determined by
compatible values on `F₁ Q` and `F P` (`TauCeti.RelativeDisplayFrame.Window.lift`). A normal
decomposition `P = L ⊕ T`, `Q = L ⊕ I T` gives the normal decomposition `P^∨ = L^⊥ ⊕ T^⊥`,
`Q^∨ = L^⊥ ⊕ I T^⊥` (`Submodule.NormalDecomposition.dual`), with `L^⊥ ≅ T^∨` and `T^⊥ ≅ L^∨`; so
`P^∨ / Q^∨` has the rank of `L ≅ Q / I P`, and `Q^∨ / I P^∨` that of `T ≅ P / Q`. In a dual basis
`(bⱼ, eⱼ)` of `P`, a functional `χ` is the combination
`∑ⱼ χ (F (bⱼ)_T) • F₁^∨ (eⱼ ∘ pr_T) + ∑ⱼ χ (F₁ (bⱼ)_L) • F^∨ (eⱼ ∘ pr_L)`, and `F^∨ φ` lies in the
span of the values of `F₁^∨` because `F₁^∨ (a φ) = σ₁ a • F^∨ φ` for `a ∈ I`; so these values
generate `P^∨`.

The dual window is the unique window structure on `(P^∨, Q^∨)` whose divided Frobenius pairs with
`F₁` through `σ₁` (`TauCeti.RelativeDisplayFrame.Window.eq_dual`). Evaluation `P → P^∨∨` is an
isomorphism of windows (`TauCeti.RelativeDisplayFrame.Window.evalHom`): it is bijective since `P` is
finite projective, it identifies `Q` with `Q^∨∨` because `Q` consists of the vectors sent into `I`
by `Q^∨`, and it commutes with the divided Frobenius by the pairing identities.

The dual of the frame, as a window over itself (`TauCeti.RelativeDisplayFrame.toWindow`), has
`Q^∨ = P^∨`: duality exchanges `P / Q = S / I` and `P / Q = 0`, as it exchanges the étale and
multiplicative rank-one displays.

For the Witt `O`-frame, dual windows give the relative dual `X^∨` of a biformal strict formal
`O`-module `X`, through which polarizations `λ : X → X^∨` with `λ^∨ = -λ` are defined. The dual
depends on the uniformizer `π` through the frame, not only on the underlying `p`-divisible group.

## Main definitions

* `TauCeti.RelativeDisplayFrame.Window.dual`: the dual window `(P^∨, Q^∨, F^∨, F₁^∨)`.
* `TauCeti.RelativeDisplayFrame.Window.evalHom`: the biduality homomorphism `W → W^∨∨`.

## Main results

* `TauCeti.RelativeDisplayFrame.Window.dual_divFrobenius_apply_divFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dual_divFrobenius_apply_frobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dual_frobenius_apply_divFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dual_frobenius_apply_frobenius`: the four pairing identities.
* `TauCeti.RelativeDisplayFrame.Window.eq_dual`: the dual window is characterized by
  `F₁^∨ ψ (F₁ x) = σ₁ (ψ x)`.
* `TauCeti.RelativeDisplayFrame.Window.evalHom_bijective`,
  `TauCeti.RelativeDisplayFrame.Window.evalHom_mem_iff`: biduality, `W ≅ W^∨∨`.
* `TauCeti.RelativeDisplayFrame.toWindow_dual_submodule`: the dual of the frame window has
  `Q^∨ = P^∨`.

## References

* T. Zink, *The display of a formal p-divisible group*, Astérisque 278 (2002), Chapter 1
  (bilinear forms of displays and the dual display).
* A. Mihatsch, *Relative unitary RZ-spaces and the arithmetic fundamental lemma*,
  [arXiv:1611.06520v2](https://arxiv.org/pdf/1611.06520v2), Part III, §11.1, Definition 11.6,
  p. 42.
-/

public section

universe u v w

namespace TauCeti

namespace RelativeDisplayFrame

namespace Window

variable {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S] [Algebra O S]
  {I : Ideal S} {F : RelativeDisplayFrame π q I} {P : Type w} [AddCommGroup P] [Module S P]
  (W : F.Window P)

/-- The Frobenius `F^∨` of the dual window: `F^∨ φ` is the functional with `F₁ x ↦ σ (φ x)` and
`F y ↦ θ σ (φ y)`. -/
private noncomputable def dualFrobenius :
    Module.Dual S P →ₛₗ[(F.frobenius : S →+* S)] Module.Dual S P where
  toFun φ := W.lift ((F.frobenius : S →+* S).toSemilinearMap ∘ₛₗ (φ ∘ₗ W.submodule.subtype))
    (F.constant • (F.frobenius : S →+* S).toSemilinearMap ∘ₛₗ φ) fun a x _ ↦ by
      simp [F.frobenius_eq_constant_mul a]
      ring
  map_add' φ ψ := (W.eq_lift _ _ _ fun x ↦ by simp).symm
  map_smul' s φ := (W.eq_lift _ _ _ fun x ↦ by simp).symm

/-- `σ₁ ∘ ψ` on `Q`, for `ψ ∈ Q^∨`. -/
private noncomputable def divFrobeniusCompDual (ψ : W.submodule.dualToIdeal I) :
    W.submodule →ₛₗ[(F.frobenius : S →+* S)] S :=
  F.divFrobenius ∘ₛₗ (((ψ : Module.Dual S P) ∘ₗ W.submodule.subtype).codRestrict
    (I.restrictScalars S) fun x ↦ Submodule.mem_dualToIdeal.mp ψ.property x x.property)

private theorem divFrobeniusCompDual_apply (ψ : W.submodule.dualToIdeal I) (x : W.submodule) :
    W.divFrobeniusCompDual ψ x =
      F.divFrobenius ⟨(ψ : Module.Dual S P) x,
        Submodule.mem_dualToIdeal.mp ψ.property x x.property⟩ :=
  (rfl)

/-- The divided Frobenius `F₁^∨` of the dual window: for `ψ ∈ Q^∨`, `F₁^∨ ψ` is the functional
with `F₁ x ↦ σ₁ (ψ x)` and `F y ↦ σ (ψ y)`. -/
private noncomputable def dualDivFrobenius :
    W.submodule.dualToIdeal I →ₛₗ[(F.frobenius : S →+* S)] Module.Dual S P where
  toFun ψ := W.lift (W.divFrobeniusCompDual ψ)
    ((F.frobenius : S →+* S).toSemilinearMap ∘ₛₗ (ψ : Module.Dual S P)) fun a x hx ↦ by
      rw [divFrobeniusCompDual_apply, show (⟨(ψ : Module.Dual S P) ((a : S) • x), _⟩ : I) =
        (ψ : Module.Dual S P) x • a from Subtype.ext (by simp [mul_comm]), F.divFrobenius_smul]
      simp [mul_comm]
  map_add' φ ψ := (W.eq_lift _ _ _ fun x ↦ by
    simp only [LinearMap.add_apply, lift_divFrobenius, divFrobeniusCompDual_apply, ← map_add]
    exact congrArg F.divFrobenius (Subtype.ext (by simp))).symm
  map_smul' s φ := (W.eq_lift _ _ _ fun x ↦ by
    simp only [LinearMap.smul_apply, lift_divFrobenius, divFrobeniusCompDual_apply, smul_eq_mul]
    exact (F.divFrobenius.map_smulₛₗ s _).symm).symm

private theorem dualFrobenius_apply_divFrobenius (φ : Module.Dual S P) (x : W.submodule) :
    W.dualFrobenius φ (W.divFrobenius x) = F.frobenius (φ x) := by
  simp [dualFrobenius]

private theorem dualFrobenius_apply_frobenius (φ : Module.Dual S P) (x : P) :
    W.dualFrobenius φ (W.frobenius x) = F.constant * F.frobenius (φ x) := by
  simp [dualFrobenius]

private theorem dualDivFrobenius_apply_divFrobenius (ψ : W.submodule.dualToIdeal I)
    (x : W.submodule) :
    W.dualDivFrobenius ψ (W.divFrobenius x) =
      F.divFrobenius ⟨(ψ : Module.Dual S P) x,
        Submodule.mem_dualToIdeal.mp ψ.property x x.property⟩ := by
  simp [dualDivFrobenius, divFrobeniusCompDual_apply]

private theorem dualDivFrobenius_apply_frobenius (ψ : W.submodule.dualToIdeal I) (x : P) :
    W.dualDivFrobenius ψ (W.frobenius x) = F.frobenius ((ψ : Module.Dual S P) x) := by
  simp [dualDivFrobenius]

private theorem dualDivFrobenius_smul (a : I) (φ : Module.Dual S P)
    (h : (a : S) • φ ∈ W.submodule.dualToIdeal I) :
    W.dualDivFrobenius ⟨(a : S) • φ, h⟩ = F.divFrobenius a • W.dualFrobenius φ := by
  refine LinearMap.ext_on_range W.span_range_divFrobenius fun x ↦ ?_
  rw [dualDivFrobenius_apply_divFrobenius]
  refine (congrArg F.divFrobenius (show _ = φ x • a from Subtype.ext ?_)).trans ?_
  · simp [mul_comm]
  · rw [F.divFrobenius_smul, LinearMap.smul_apply, dualFrobenius_apply_divFrobenius, smul_eq_mul,
      mul_comm]

/-- `F^∨ φ` lies in the span of the values of `F₁^∨`, because `σ₁ a • F^∨ φ = F₁^∨ (a φ)` for
`a ∈ I` and the values of `σ₁` generate `S`. -/
private theorem dualFrobenius_mem_span (φ : Module.Dual S P) :
    W.dualFrobenius φ ∈ Submodule.span S (Set.range W.dualDivFrobenius) := by
  have : Ideal.span (Set.range F.divFrobenius) ≤
      (Submodule.span S (Set.range W.dualDivFrobenius)).comap
        (LinearMap.toSpanSingleton S _ (W.dualFrobenius φ)) := by
    rw [Ideal.span, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simpa [← W.dualDivFrobenius_smul a φ (Submodule.smul_mem_dualToIdeal a.property φ)] using
      Submodule.subset_span (Set.mem_range_self (f := W.dualDivFrobenius) _)
  have h1 := this (F.span_range_divFrobenius ▸ Submodule.mem_top (x := (1 : S)))
  rwa [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, one_smul] at h1

private theorem span_range_dualDivFrobenius :
    Submodule.span S (Set.range W.dualDivFrobenius) = ⊤ := by
  obtain ⟨D⟩ := W.nonempty_normalDecomposition
  have := W.finite
  have := W.projective
  -- In a dual basis `(bⱼ, eⱼ)` of `P`, every functional is a combination of values of `F₁^∨` on
  -- `eⱼ ∘ pr_T ∈ Q^∨` and of `F^∨` on `eⱼ ∘ pr_L`; the latter lie in the span of the former.
  rw [eq_top_iff]
  rintro χ -
  obtain ⟨n, b, e, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := S) (M := P)
  set pL := D.L.projection D.T D.isCompl
  set pT := D.T.projection D.L D.isCompl.symm
  have hpL (x : P) : pL x ∈ W.submodule := D.L_le (Submodule.projection_apply_mem _ _)
  have hpT (x : W.submodule) : pT x ∈ I • (⊤ : Submodule S P) :=
    Submodule.smul_mono le_rfl le_top (D.mem_iff.mp x.property)
  have hψ (j : Fin n) : e j ∘ₗ pT ∈ W.submodule.dualToIdeal I :=
    Submodule.mem_dualToIdeal.mpr fun x hx ↦ (e j).apply_mem_of_mem_smul_top (hpT ⟨x, hx⟩)
  have hχ : χ = ∑ j, χ (W.frobenius (pT (b j))) • W.dualDivFrobenius ⟨_, hψ j⟩ +
      ∑ j, χ (W.divFrobenius ⟨pL (b j), hpL _⟩) • W.dualFrobenius (e j ∘ₗ pL) := by
    refine LinearMap.ext_on_range W.span_range_divFrobenius fun x ↦ ?_
    have hc (j : Fin n) : e j (pT x) ∈ I := (e j).apply_mem_of_mem_smul_top (hpT x)
    have hx : x = ∑ j, (⟨e j (pT x) • pT (b j), W.smul_mem (hc j) _⟩ : W.submodule) +
        ∑ j, e j (pL x) • (⟨pL (b j), hpL _⟩ : W.submodule) := by
      have hL := congrArg pL (hb (pL x))
      have hT := congrArg pT (hb (pT x))
      simp only [map_sum, map_smul] at hL hT
      rw [Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)] at hL hT
      ext
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, hL, hT]
      exact ((add_comm _ _).trans (Submodule.projection_add_projection_eq_self D.isCompl _)).symm
    conv_lhs => rw [hx]
    simp only [map_add, map_sum, map_smulₛₗ, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, dualDivFrobenius_apply_divFrobenius,
      dualFrobenius_apply_divFrobenius, LinearMap.comp_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [W.divFrobenius_smul ⟨_, hc j⟩, map_smul, smul_eq_mul, mul_comm]
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hχ]
  exact add_mem
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (W.dualFrobenius_mem_span _))

/-- The *dual window* `(P^∨, Q^∨, F^∨, F₁^∨)` of a window `(P, Q, F, F₁)`: `P^∨ = Hom_S(P, S)`,
`Q^∨ = {φ | φ Q ⊆ I}`, and `F₁^∨`, `F^∨` determined by `F₁^∨ ψ (F₁ x) = σ₁ (ψ x)` for `ψ ∈ Q^∨`
and `x ∈ Q` (`TauCeti.RelativeDisplayFrame.Window.eq_dual`), so that the evaluation pairing is a
bilinear form of windows with values in the frame (Mihatsch, Definition 11.6). -/
noncomputable def dual : F.Window (Module.Dual S P) where
  submodule := W.submodule.dualToIdeal I
  nonempty_normalDecomposition := by
    have := W.finite
    have := W.projective
    exact ⟨W.nonempty_normalDecomposition.some.dual⟩
  finite := by
    have := W.finite
    have := W.projective
    infer_instance
  projective := by
    have := W.finite
    have := W.projective
    infer_instance
  frobenius := W.dualFrobenius
  divFrobenius := W.dualDivFrobenius
  divFrobenius_smul a φ h := W.dualDivFrobenius_smul a φ h
  span_range_divFrobenius := W.span_range_dualDivFrobenius

@[simp]
theorem dual_submodule : W.dual.submodule = W.submodule.dualToIdeal I :=
  (rfl)

/-- `Q^∨` consists of the functionals sending `Q` into `I`. -/
theorem mem_dual_submodule {φ : Module.Dual S P} :
    φ ∈ W.dual.submodule ↔ ∀ x ∈ W.submodule, φ x ∈ I := by
  simp

/-- `F₁^∨ ψ (F₁ x) = σ₁ (ψ x)` for `ψ ∈ Q^∨` and `x ∈ Q`: the evaluation pairing is a bilinear form
of windows. -/
@[simp]
theorem dual_divFrobenius_apply_divFrobenius (ψ : W.dual.submodule) (x : W.submodule) :
    W.dual.divFrobenius ψ (W.divFrobenius x) =
      F.divFrobenius ⟨(ψ : Module.Dual S P) x, W.mem_dual_submodule.mp ψ.property x x.property⟩ :=
  W.dualDivFrobenius_apply_divFrobenius ψ x

/-- `F₁^∨ ψ (F y) = σ (ψ y)` for `ψ ∈ Q^∨` and `y ∈ P`. -/
@[simp]
theorem dual_divFrobenius_apply_frobenius (ψ : W.dual.submodule) (y : P) :
    W.dual.divFrobenius ψ (W.frobenius y) = F.frobenius ((ψ : Module.Dual S P) y) :=
  W.dualDivFrobenius_apply_frobenius ψ y

/-- `F^∨ φ (F₁ x) = σ (φ x)` for `φ ∈ P^∨` and `x ∈ Q`. -/
@[simp]
theorem dual_frobenius_apply_divFrobenius (φ : Module.Dual S P) (x : W.submodule) :
    W.dual.frobenius φ (W.divFrobenius x) = F.frobenius (φ x) :=
  W.dualFrobenius_apply_divFrobenius φ x

/-- `F^∨ φ (F y) = θ σ (φ y)` for `φ ∈ P^∨` and `y ∈ P`, where `θ` is the frame constant. -/
@[simp]
theorem dual_frobenius_apply_frobenius (φ : Module.Dual S P) (y : P) :
    W.dual.frobenius φ (W.frobenius y) = F.constant * F.frobenius (φ y) :=
  W.dualFrobenius_apply_frobenius φ y

/-- The dual window is the only window structure on `P^∨` with submodule `Q^∨` whose divided
Frobenius satisfies `F₁' ψ (F₁ x) = σ₁ (ψ x)` for `ψ ∈ Q^∨` and `x ∈ Q`. -/
theorem eq_dual {W' : F.Window (Module.Dual S P)} (hQ : W'.submodule = W.dual.submodule)
    (h : ∀ (ψ : W'.submodule) (x : W.submodule), W'.divFrobenius ψ (W.divFrobenius x) =
      F.divFrobenius ⟨(ψ : Module.Dual S P) x,
        W.mem_dual_submodule.mp (hQ ▸ ψ.property) x x.property⟩) :
    W' = W.dual :=
  Window.ext hQ fun ψ hψ ↦ LinearMap.ext_on_range W.span_range_divFrobenius fun x ↦ by
    rw [h, dual_divFrobenius_apply_divFrobenius]

/-- **Biduality.** The evaluation map `P → P^∨∨`, `x ↦ (φ ↦ φ x)`, is a homomorphism of windows
`W → W^∨∨`. It is an isomorphism: it is bijective
(`TauCeti.RelativeDisplayFrame.Window.evalHom_bijective`) and `x ∈ Q` exactly when its image lies
in `Q^∨∨` (`TauCeti.RelativeDisplayFrame.Window.evalHom_mem_iff`). -/
noncomputable def evalHom : Hom W W.dual.dual where
  toLinearMap := Module.Dual.eval S P
  map_mem' x hx := W.dual.mem_dual_submodule.mpr fun ψ hψ ↦ W.mem_dual_submodule.mp hψ x hx
  map_divFrobenius' x :=
    LinearMap.ext_on_range W.dual.span_range_divFrobenius fun ψ ↦ by simp

@[simp]
theorem evalHom_apply (x : P) (φ : Module.Dual S P) : W.evalHom x φ = φ x :=
  (rfl)

theorem evalHom_bijective : Function.Bijective W.evalHom := by
  have := W.finite
  have := W.projective
  exact Module.bijective_dual_eval S P

/-- The biduality map identifies `Q` with `Q^∨∨`. -/
theorem evalHom_mem_iff {x : P} : W.evalHom x ∈ W.dual.dual.submodule ↔ x ∈ W.submodule := by
  have := W.finite
  have := W.projective
  rw [W.dual.mem_dual_submodule,
    W.nonempty_normalDecomposition.some.mem_iff_forall_mem_dualToIdeal]
  simp

end Window

/-- The dual of the frame `(S, I, σ, σ₁)`, as a window over itself, has `Q^∨ = P^∨`: a functional
`φ` on `S` sends `a ∈ I` to `a φ 1 ∈ I` (`Submodule.dualToIdeal_self`). Duality exchanges
`P / Q = S / I` and `P / Q = 0`. -/
theorem toWindow_dual_submodule {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S]
    [Algebra O S] {I : Ideal S} (F : RelativeDisplayFrame π q I) :
    F.toWindow.dual.submodule = ⊤ := by
  simp

end RelativeDisplayFrame

end TauCeti
