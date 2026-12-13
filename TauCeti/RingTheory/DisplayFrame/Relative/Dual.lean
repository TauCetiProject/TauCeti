/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DisplayFrame.Relative.Window

import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-!
# Dual windows

Let `(S, I, σ, σ₁)` be an `O`-frame with frame constant `θ` and `(P, Q, F, F₁)` a window over it.
The *dual window* (`TauCeti.RelativeDisplayFrame.Window.dual`) has the module
`P^* = Hom_S(P, S)`, the dual filtration `Q^∨ = {φ | φ Q ⊆ I}` (`Submodule.dualFiltration`), and
the Frobenius `F^∨` and divided Frobenius `F₁^∨` determined by

`(F^∨ φ) (F₁ x) = σ (φ x)` and `(F₁^∨ φ) (F₁ x) = σ₁ (φ x)` for `x ∈ Q`,

so that the evaluation pairing `P^* × P → S` is a pairing of windows; it then also satisfies
`(F₁^∨ φ) (F x) = σ (φ x)` and `(F^∨ φ) (F x) = θ σ (φ x)`. These identities are the definition of
the dual window of Ahsendorf–Cheng–Zink and Mihatsch, which is given there through a normal
decomposition. A normal decomposition `P = L ⊕ T`, `Q = L ⊕ I T` gives the normal decomposition
`P^* = L^⊥ ⊕ T^⊥`, `Q^∨ = L^⊥ ⊕ I T^⊥` (`Submodule.NormalDecomposition.dual`), in which `L^⊥` is
the dual of `T` and `T^⊥` the dual of `L` (`Submodule.dualAnnihilatorEquivOfIsCompl`). Over the
Witt `O`-frame, the relative dual of a biformal strict formal `O`-module is defined through the
dual of its `O`-display (Mihatsch, Definition 11.6).

The existence of `F^∨ φ` rests on the normal coordinates of the Frobenius: for a normal
decomposition, the `σ`-semilinear map `Ψ : P → P` equal to `F₁` on `L` and to `F` on `T`
(`TauCeti.RelativeDisplayFrame.Window.normalFrobenius`) has image generating `P`, so its
linearization `S ⊗_σ P → P` is a surjection of finite projective modules. These have the same
rank at every maximal ideal `𝔪`, because `σ⁻¹ 𝔪 = 𝔪` (`π ∈ 𝔪` and `σ s ≡ s ^ q` modulo `π`), so the
linearization is an isomorphism, and every `σ`-semilinear map out of `P` factors uniquely through
`Ψ` (`TauCeti.RelativeDisplayFrame.Window.existsUnique_comp_normalFrobenius`). In these coordinates
`F^∨ φ ∘ Ψ` is `x ↦ σ (φ (π_L x)) + θ σ (φ (π_T x))` and, for `φ ∈ Q^∨`, `F₁^∨ φ ∘ Ψ` is
`x ↦ σ₁ (φ (π_L x)) + σ (φ (π_T x))`.

The dual is reflexive: evaluation `P → P^{**}` is an isomorphism of windows from a window to its
double dual (`TauCeti.RelativeDisplayFrame.Window.toDualDual`, with inverse
`TauCeti.RelativeDisplayFrame.Window.ofDualDual`). On filtrations it rests on
`Q = {x | φ x ∈ I for all φ ∈ Q^∨}`
(`Submodule.NormalDecomposition.mem_iff_forall_mem_dualFiltration`).

## Main definitions

* `TauCeti.RelativeDisplayFrame.Window.normalFrobenius`: the map `Ψ` of a normal decomposition.
* `TauCeti.RelativeDisplayFrame.Window.normalFrobeniusLift`: the factorization of a `σ`-semilinear
  map through `Ψ`.
* `TauCeti.RelativeDisplayFrame.Window.dualFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dualDivFrobenius`: the operators `F^∨` and `F₁^∨`.
* `TauCeti.RelativeDisplayFrame.Window.dual`: the dual window.
* `TauCeti.RelativeDisplayFrame.Window.toDualDual`,
  `TauCeti.RelativeDisplayFrame.Window.ofDualDual`: the biduality isomorphism and its inverse, as
  homomorphisms of windows.

## Main results

* `TauCeti.RelativeDisplayFrame.Window.existsUnique_comp_normalFrobenius`: the linearization of `Ψ`
  is an isomorphism, as a unique factorization property.
* `TauCeti.RelativeDisplayFrame.Window.dualFrobenius_apply_divFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dualDivFrobenius_apply_divFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dualFrobenius_apply_frobenius`,
  `TauCeti.RelativeDisplayFrame.Window.dualDivFrobenius_apply_frobenius`: the evaluation pairing is
  a pairing of windows.
* `TauCeti.RelativeDisplayFrame.Window.span_range_dualDivFrobenius`: the image of `F₁^∨` generates
  `P^*`.
* `TauCeti.RelativeDisplayFrame.Window.eq_dual`: the dual window is the only window structure on
  `(P^*, Q^∨)` whose divided Frobenius satisfies `(F₁^∨ φ) (F₁ x) = σ₁ (φ x)`.
* `TauCeti.RelativeDisplayFrame.Window.ofDualDual_comp_toDualDual`,
  `TauCeti.RelativeDisplayFrame.Window.toDualDual_comp_ofDualDual`: biduality.
* `TauCeti.RelativeDisplayFrame.toWindow_dual_submodule`: the dual of the frame, as a window over
  itself, has filtration `Q^∨ = P^*`.

## References

* T. Ahsendorf, C. Cheng and T. Zink, *`O`-displays and `π`-divisible formal `O`-modules*,
  J. Algebra 457 (2016), §3.
* A. Mihatsch, *Relative unitary RZ-spaces and the arithmetic fundamental lemma*,
  [arXiv:1611.06520v2](https://arxiv.org/pdf/1611.06520v2), Part III, §11.1, Definition 11.6,
  Lemma 11.2 and Remark 11.11, pp. 42–43.
* E. Lau, *Frames and finite group schemes over complete regular local rings*, Doc. Math. 15
  (2010), §2, for the normal coordinates of windows over frames.
-/

public section

universe u v w w'

open Module Submodule

namespace TauCeti

namespace RelativeDisplayFrame

namespace Window

variable {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S] [Algebra O S]
  {I : Ideal S} {F : RelativeDisplayFrame π q I} {P : Type w} [AddCommGroup P] [Module S P]
  (W : F.Window P)

/-! ### The Frobenius in normal coordinates -/

section NormalFrobenius

variable (D : W.submodule.NormalDecomposition I)

/-- The `σ`-semilinear map `Ψ : P → P` of a normal decomposition `P = L ⊕ T`, `Q = L ⊕ I T`: the
divided Frobenius `F₁` on `L` and the Frobenius `F` on `T`. Every `σ`-semilinear map out of `P`
factors uniquely through it (`TauCeti.RelativeDisplayFrame.Window.normalFrobeniusLift`): its
linearization `S ⊗_σ P → P` is an isomorphism. -/
noncomputable def normalFrobenius : P →ₛₗ[(F.frobenius : S →+* S)] P :=
  W.divFrobenius ∘ₛₗ (Submodule.inclusion D.L_le ∘ₗ D.L.projectionOnto D.T D.isCompl) +
    W.frobenius ∘ₛₗ D.T.projection D.L D.isCompl.symm

/-- `Ψ x = F₁ (π_L x) + F (π_T x)` for the projections `π_L` and `π_T` of `P = L ⊕ T`. -/
theorem normalFrobenius_apply (x : P) :
    W.normalFrobenius D x = W.divFrobenius ⟨D.L.projection D.T D.isCompl x,
      D.L_le (projection_apply_mem _ x)⟩ + W.frobenius (D.T.projection D.L D.isCompl.symm x) :=
  (rfl)

/-- `Ψ` is the divided Frobenius on `L`. -/
theorem normalFrobenius_of_mem_L {x : P} (hx : x ∈ D.L) :
    W.normalFrobenius D x = W.divFrobenius ⟨x, D.L_le hx⟩ := by
  simp [normalFrobenius_apply, projection_apply_of_mem_left D.isCompl hx,
    projection_apply_of_mem_right D.isCompl.symm hx]

/-- `Ψ` is the Frobenius on `T`. -/
theorem normalFrobenius_of_mem_T {x : P} (hx : x ∈ D.T) :
    W.normalFrobenius D x = W.frobenius x := by
  have h0 : D.L.projection D.T D.isCompl x = 0 := projection_apply_of_mem_right D.isCompl hx
  simp only [normalFrobenius_apply, projection_apply_of_mem_left D.isCompl.symm hx]
  rw [add_eq_right, ← W.divFrobenius.map_zero]
  exact congrArg W.divFrobenius (Subtype.ext h0)

/-- The divided Frobenius of `a t`, for `a ∈ I` and `t ∈ T`, is `σ₁ a • Ψ t`. -/
theorem divFrobenius_smul_of_mem_T {a : S} (ha : a ∈ I) {t : P} (ht : t ∈ D.T)
    (h : a • t ∈ W.submodule) :
    W.divFrobenius ⟨a • t, h⟩ = F.divFrobenius ⟨a, ha⟩ • W.normalFrobenius D t := by
  rw [W.normalFrobenius_of_mem_T D ht]
  exact W.divFrobenius_smul ⟨a, ha⟩ t h

/-- The image of `Ψ` generates `P`, as the image of the divided Frobenius does. -/
theorem span_range_normalFrobenius : span S (Set.range (W.normalFrobenius D)) = ⊤ := by
  set N := span S (Set.range (W.normalFrobenius D))
  have key : N.mkQ ∘ₛₗ W.divFrobenius = 0 := by
    refine D.linearMap_ext (fun x hx ↦ ?_) fun a ha t ht h ↦ ?_
    · rw [LinearMap.comp_apply, LinearMap.zero_apply, mkQ_apply, Quotient.mk_eq_zero,
        ← W.normalFrobenius_of_mem_L D hx]
      exact subset_span ⟨x, rfl⟩
    · rw [LinearMap.comp_apply, LinearMap.zero_apply, mkQ_apply, Quotient.mk_eq_zero,
        W.divFrobenius_smul_of_mem_T D ha ht h]
      exact N.smul_mem _ (subset_span ⟨t, rfl⟩)
  rw [eq_top_iff, ← W.span_range_divFrobenius, span_le]
  rintro _ ⟨x, rfl⟩
  simpa using LinearMap.congr_fun key x

/-- Every `σ`-semilinear map `g` out of `P` factors uniquely as `h ∘ Ψ` with `h` linear; that is,
the linearization `S ⊗_σ P → P` of `Ψ` is an isomorphism. -/
theorem existsUnique_comp_normalFrobenius {M : Type w'} [AddCommMonoid M] [Module S M]
    (g : P →ₛₗ[(F.frobenius : S →+* S)] M) :
    ∃! h : P →ₗ[S] M, h ∘ₛₗ W.normalFrobenius D = g := by
  -- the linearization is a surjection of finite projective modules, of the same rank at every
  -- maximal ideal since `σ` fixes the maximal ideals
  have := W.finite
  have := W.projective
  refine LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq _ (W.span_range_normalFrobenius D)
    (fun m _ ↦ ?_) g
  congr 1
  ext1
  exact (F.comap_frobenius_eq m).symm

/-- The factorization of a `σ`-semilinear map `g` out of `P` through `Ψ`: the unique linear map
with `normalFrobeniusLift D g (Ψ x) = g x`. -/
noncomputable def normalFrobeniusLift {M : Type w'} [AddCommMonoid M] [Module S M]
    (g : P →ₛₗ[(F.frobenius : S →+* S)] M) : P →ₗ[S] M :=
  (W.existsUnique_comp_normalFrobenius D g).exists.choose

@[simp]
theorem normalFrobeniusLift_normalFrobenius {M : Type w'} [AddCommMonoid M] [Module S M]
    (g : P →ₛₗ[(F.frobenius : S →+* S)] M) (x : P) :
    W.normalFrobeniusLift D g (W.normalFrobenius D x) = g x :=
  LinearMap.congr_fun (W.existsUnique_comp_normalFrobenius D g).exists.choose_spec x

/-- Linear maps out of `P` agreeing on the image of `Ψ` are equal. -/
theorem linearMap_ext_normalFrobenius {M : Type w'} [AddCommMonoid M] [Module S M]
    {h h' : P →ₗ[S] M} (hh : ∀ x, h (W.normalFrobenius D x) = h' (W.normalFrobenius D x)) :
    h = h' :=
  LinearMap.ext_on_range (W.span_range_normalFrobenius D) hh

end NormalFrobenius

/-! ### The dual window -/

section Dual

/-- For `φ ∈ P^*` there is a functional `g` with `g (F₁ x) = σ (φ x)` for `x ∈ Q`: in normal
coordinates `g ∘ Ψ` is `x ↦ σ (φ (π_L x)) + θ σ (φ (π_T x))`. -/
private theorem exists_dualFrobenius (φ : Dual S P) :
    ∃ g : Dual S P, ∀ x : W.submodule, g (W.divFrobenius x) = F.frobenius (φ x) := by
  obtain ⟨D⟩ := W.nonempty_normalDecomposition
  let σ' := (F.frobenius : S →+* S).toSemilinearMap
  have hσ' (s : S) : σ' s = F.frobenius s := rfl
  let g := W.normalFrobeniusLift D (σ' ∘ₛₗ (φ ∘ₗ D.L.projection D.T D.isCompl) +
    F.constant • (σ' ∘ₛₗ (φ ∘ₗ D.T.projection D.L D.isCompl.symm)))
  have key : g ∘ₛₗ W.divFrobenius = σ' ∘ₛₗ (φ ∘ₗ W.submodule.subtype) := by
    refine D.linearMap_ext (fun x hx ↦ ?_) fun a ha t ht h ↦ ?_
    · simp [g, σ', ← W.normalFrobenius_of_mem_L D hx, projection_apply_of_mem_left D.isCompl hx,
        projection_apply_of_mem_right D.isCompl.symm hx]
    · simp only [LinearMap.comp_apply, W.divFrobenius_smul_of_mem_T D ha ht h, map_smul,
        normalFrobeniusLift_normalFrobenius, g, LinearMap.add_apply, LinearMap.smul_apply,
        projection_apply_of_mem_right D.isCompl ht, projection_apply_of_mem_left D.isCompl.symm ht,
        map_zero, hσ', coe_subtype, smul_eq_mul, zero_add, map_mul]
      rw [F.frobenius_eq_constant_mul ⟨a, ha⟩]
      ring
  exact ⟨g, fun x ↦ LinearMap.congr_fun key x⟩

/-- For `φ ∈ Q^∨` there is a functional `g` with `g (F₁ x) = σ₁ (φ x)` for `x ∈ Q`: in normal
coordinates `g ∘ Ψ` is `x ↦ σ₁ (φ (π_L x)) + σ (φ (π_T x))`. -/
private theorem exists_dualDivFrobenius (φ : W.submodule.dualFiltration I) :
    ∃ g : Dual S P, ∀ x : W.submodule,
      g (W.divFrobenius x) =
        F.divFrobenius ⟨(φ : Dual S P) x, mem_dualFiltration.1 φ.property x x.property⟩ := by
  obtain ⟨D⟩ := W.nonempty_normalDecomposition
  let σ' := (F.frobenius : S →+* S).toSemilinearMap
  have hσ' (s : S) : σ' s = F.frobenius s := rfl
  let φI : P →ₗ[S] I := LinearMap.codRestrict I ((φ : Dual S P) ∘ₗ D.L.projection D.T D.isCompl)
    fun x ↦ mem_dualFiltration.1 φ.property _ (D.L_le (projection_apply_mem _ x))
  let g := W.normalFrobeniusLift D (F.divFrobenius ∘ₛₗ φI +
    σ' ∘ₛₗ ((φ : Dual S P) ∘ₗ D.T.projection D.L D.isCompl.symm))
  let φQ : W.submodule →ₗ[S] I := LinearMap.codRestrict I ((φ : Dual S P) ∘ₗ W.submodule.subtype)
    fun x ↦ mem_dualFiltration.1 φ.property x x.property
  have hφQ (y : W.submodule) :
      φQ y = ⟨(φ : Dual S P) y, mem_dualFiltration.1 φ.property y y.property⟩ :=
    Subtype.ext (LinearMap.codRestrict_apply _ _ y)
  have key : g ∘ₛₗ W.divFrobenius = F.divFrobenius ∘ₛₗ φQ := by
    refine D.linearMap_ext (fun x hx ↦ ?_) fun a ha t ht h ↦ ?_
    · rw [LinearMap.comp_apply, ← W.normalFrobenius_of_mem_L D hx,
        normalFrobeniusLift_normalFrobenius]
      have hφI : φI x = ⟨(φ : Dual S P) x, mem_dualFiltration.1 φ.property x (D.L_le hx)⟩ :=
        Subtype.ext (by simp [φI, projection_apply_of_mem_left D.isCompl hx])
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hφI,
        projection_apply_of_mem_right D.isCompl.symm hx, map_zero, add_zero]
      rw [hφQ]
    · have h0 : φI t = 0 := Subtype.ext (by
        simp [φI, projection_apply_of_mem_right D.isCompl ht])
      rw [LinearMap.comp_apply, W.divFrobenius_smul_of_mem_T D ha ht h, map_smul,
        normalFrobeniusLift_normalFrobenius]
      have hat : φQ ⟨a • t, h⟩ = (φ : Dual S P) t • ⟨a, ha⟩ := Subtype.ext (by simp [hφQ, mul_comm])
      simp only [LinearMap.add_apply, LinearMap.comp_apply, h0, map_zero, zero_add, hσ',
        projection_apply_of_mem_left D.isCompl.symm ht, smul_eq_mul, hat, F.divFrobenius_smul]
      ring
  exact ⟨g, fun x ↦ (LinearMap.congr_fun key x).trans (congrArg F.divFrobenius (hφQ x))⟩

/-- The Frobenius `F^∨` of the dual window, on `P^* = Hom_S(P, S)`: the `σ`-semilinear map with
`(F^∨ φ) (F₁ x) = σ (φ x)` for `x ∈ Q`
(`TauCeti.RelativeDisplayFrame.Window.dualFrobenius_apply_divFrobenius`). -/
noncomputable def dualFrobenius : Dual S P →ₛₗ[(F.frobenius : S →+* S)] Dual S P where
  toFun φ := (W.exists_dualFrobenius φ).choose
  -- the left sides are rewritten by `rw`: their coercion is at `P →ₗ[S] S` rather than at
  -- `Dual S P`, so the reducible matching of `simp` does not find the specification there
  map_add' φ ψ := W.linearMap_ext_divFrobenius fun x ↦ by
    have hs (φ : Dual S P) := (W.exists_dualFrobenius φ).choose_spec x
    rw [hs]
    simp only [LinearMap.add_apply, hs, map_add]
  map_smul' c φ := W.linearMap_ext_divFrobenius fun x ↦ by
    have hs (φ : Dual S P) := (W.exists_dualFrobenius φ).choose_spec x
    rw [hs]
    simp only [LinearMap.smul_apply, hs, smul_eq_mul, map_mul, AlgHom.coe_toRingHom]

/-- `(F^∨ φ) (F₁ x) = σ (φ x)` for `x ∈ Q`; this determines `F^∨ φ`. -/
@[simp]
theorem dualFrobenius_apply_divFrobenius (φ : Dual S P) (x : W.submodule) :
    W.dualFrobenius φ (W.divFrobenius x) = F.frobenius (φ x) :=
  (W.exists_dualFrobenius φ).choose_spec x

/-- The divided Frobenius `F₁^∨` of the dual window, on the dual filtration
`Q^∨ = {φ | φ Q ⊆ I}`: the `σ`-semilinear map with `(F₁^∨ φ) (F₁ x) = σ₁ (φ x)` for `x ∈ Q`
(`TauCeti.RelativeDisplayFrame.Window.dualDivFrobenius_apply_divFrobenius`). -/
noncomputable def dualDivFrobenius :
    W.submodule.dualFiltration I →ₛₗ[(F.frobenius : S →+* S)] Dual S P where
  toFun φ := (W.exists_dualDivFrobenius φ).choose
  map_add' φ ψ := W.linearMap_ext_divFrobenius fun x ↦ by
    rw [LinearMap.add_apply, (W.exists_dualDivFrobenius _).choose_spec,
      (W.exists_dualDivFrobenius φ).choose_spec, (W.exists_dualDivFrobenius ψ).choose_spec,
      ← map_add]
    exact congrArg F.divFrobenius (Subtype.ext (by simp))
  map_smul' c φ := W.linearMap_ext_divFrobenius fun x ↦ by
    rw [LinearMap.smul_apply, (W.exists_dualDivFrobenius _).choose_spec,
      (W.exists_dualDivFrobenius φ).choose_spec]
    exact (congrArg F.divFrobenius (Subtype.ext (by simp))).trans (F.divFrobenius_smul c _)

/-- `(F₁^∨ φ) (F₁ x) = σ₁ (φ x)` for `φ ∈ Q^∨` and `x ∈ Q`; this determines `F₁^∨ φ`. -/
@[simp]
theorem dualDivFrobenius_apply_divFrobenius (φ : W.submodule.dualFiltration I)
    (x : W.submodule) :
    W.dualDivFrobenius φ (W.divFrobenius x) =
      F.divFrobenius ⟨(φ : Dual S P) x, mem_dualFiltration.1 φ.property x x.property⟩ :=
  (W.exists_dualDivFrobenius φ).choose_spec x

/-- `(F^∨ φ) (F x) = θ σ (φ x)`, for `θ` the frame constant. -/
@[simp]
theorem dualFrobenius_apply_frobenius (φ : Dual S P) (x : P) :
    W.dualFrobenius φ (W.frobenius x) = F.constant * F.frobenius (φ x) := by
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  rw [← map_smul, ← W.divFrobenius_smul a x (W.smul_mem a.property x),
    dualFrobenius_apply_divFrobenius]
  simp [F.frobenius_eq_constant_mul a]
  ring

/-- `(F₁^∨ φ) (F x) = σ (φ x)` for `φ ∈ Q^∨`. -/
@[simp]
theorem dualDivFrobenius_apply_frobenius (φ : W.submodule.dualFiltration I) (x : P) :
    W.dualDivFrobenius φ (W.frobenius x) = F.frobenius ((φ : Dual S P) x) := by
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  rw [← map_smul, ← W.divFrobenius_smul a x (W.smul_mem a.property x),
    dualDivFrobenius_apply_divFrobenius, smul_eq_mul, mul_comm, ← smul_eq_mul]
  exact (congrArg F.divFrobenius (Subtype.ext (by simp [mul_comm]))).trans
    (F.divFrobenius_smul _ _)

/-- `F₁^∨ (a φ) = σ₁ a • F^∨ φ` for `a ∈ I` and `φ ∈ P^*`. -/
theorem dualDivFrobenius_smul (a : I) (φ : Dual S P)
    (h : (a : S) • φ ∈ W.submodule.dualFiltration I) :
    W.dualDivFrobenius ⟨(a : S) • φ, h⟩ = F.divFrobenius a • W.dualFrobenius φ := by
  refine W.linearMap_ext_divFrobenius fun x ↦ ?_
  rw [dualDivFrobenius_apply_divFrobenius]
  refine (congrArg F.divFrobenius
    (Subtype.ext ?_ : _ = (φ (x : P) • a : I))).trans ?_
  · simp [mul_comm]
  · simp [F.divFrobenius_smul, mul_comm]

variable (D : W.submodule.NormalDecomposition I)

/-- In normal coordinates, `(F^∨ φ) (Ψ y) = σ (φ (π_L y)) + θ σ (φ (π_T y))`. -/
theorem dualFrobenius_apply_normalFrobenius (φ : Dual S P) (y : P) :
    W.dualFrobenius φ (W.normalFrobenius D y) =
      F.frobenius (φ (D.L.projection D.T D.isCompl y)) +
        F.constant * F.frobenius (φ (D.T.projection D.L D.isCompl.symm y)) := by
  rw [normalFrobenius_apply, map_add, dualFrobenius_apply_divFrobenius,
    dualFrobenius_apply_frobenius]

/-- In normal coordinates, `(F₁^∨ φ) (Ψ y) = σ₁ (φ (π_L y)) + σ (φ (π_T y))` for `φ ∈ Q^∨`. -/
theorem dualDivFrobenius_apply_normalFrobenius (φ : W.submodule.dualFiltration I) (y : P) :
    W.dualDivFrobenius φ (W.normalFrobenius D y) =
      F.divFrobenius ⟨(φ : Dual S P) (D.L.projection D.T D.isCompl y),
        mem_dualFiltration.1 φ.property _ (D.L_le (projection_apply_mem _ y))⟩ +
        F.frobenius ((φ : Dual S P) (D.T.projection D.L D.isCompl.symm y)) := by
  rw [normalFrobenius_apply, map_add, dualDivFrobenius_apply_divFrobenius,
    dualDivFrobenius_apply_frobenius]

/-- The image of the dual divided Frobenius generates `P^*`. -/
theorem span_range_dualDivFrobenius : span S (Set.range W.dualDivFrobenius) = ⊤ := by
  obtain ⟨D⟩ := W.nonempty_normalDecomposition
  set N := span S (Set.range W.dualDivFrobenius)
  -- `F^∨ χ` lies in the span `N`, because `σ₁ a • F^∨ χ = F₁^∨ (a χ)` for `a ∈ I` and the values
  -- `σ₁ a` generate the unit ideal
  have hF (χ : Dual S P) : W.dualFrobenius χ ∈ N := by
    refine mem_of_span_top_of_smul_mem N _ F.span_range_divFrobenius _ fun ⟨_, a, rfl⟩ ↦ ?_
    rw [← W.dualDivFrobenius_smul a χ
      (smul_top_le_dualFiltration _ _ (smul_mem_smul a.property mem_top))]
    exact subset_span ⟨_, rfl⟩
  have := W.finite
  have := W.projective
  -- with a dual basis `y = ∑ⱼ sⱼ(y) bⱼ` of `P`, every `ψ ∈ P^*` is
  -- `∑ⱼ ψ (Ψ bⱼ) • (F₁^∨ (sⱼ ∘ π_T) + F^∨ (sⱼ ∘ π_L))`, where `sⱼ ∘ π_T ∈ L^⊥ ⊆ Q^∨`
  obtain ⟨n, b, s, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := S) (M := P)
  have hL (j : Fin n) :
      s j ∘ₗ D.T.projection D.L D.isCompl.symm ∈ W.submodule.dualFiltration I :=
    D.dual.L_le <| D.dual_L ▸ comp_projection_mem_dualAnnihilator _ _ D.isCompl.symm _
  have hψ (ψ : Dual S P) : ψ = ∑ j, ψ (W.normalFrobenius D (b j)) •
      (W.dualDivFrobenius ⟨_, hL j⟩ + W.dualFrobenius (s j ∘ₗ D.L.projection D.T D.isCompl)) := by
    -- both sides are compared on the image of `Ψ`, in normal coordinates
    refine W.linearMap_ext_normalFrobenius D fun y ↦ ?_
    conv_lhs => rw [← hb y]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.comp_apply, dualDivFrobenius_apply_normalFrobenius,
      dualFrobenius_apply_normalFrobenius, projection_projection, projection_projection_eq_zero,
      map_zero, mul_zero, add_zero,
      smul_eq_mul, RingHom.id_apply, AlgHom.coe_toRingHom, ← ZeroMemClass.zero_def, zero_add]
    -- each summand is `σ (sⱼ y) ψ (Ψ bⱼ)`, by `y = π_L y + π_T y`
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_add, ← map_add, add_comm, projection_add_projection_eq_self, mul_comm]
  exact eq_top_iff.2 fun ψ _ ↦ (hψ ψ) ▸
    sum_mem fun j _ ↦ N.smul_mem _ (add_mem (subset_span ⟨_, rfl⟩) (hF _))

/-- **The dual window** `(P^*, Q^∨, F^∨, F₁^∨)` of a window `(P, Q, F, F₁)`: `P^* = Hom_S(P, S)`,
`Q^∨ = {φ | φ Q ⊆ I}`, and the Frobenius and divided Frobenius characterized by
`(F^∨ φ) (F₁ x) = σ (φ x)` and `(F₁^∨ φ) (F₁ x) = σ₁ (φ x)` for `x ∈ Q`, so that the evaluation
pairing `P^* × P → S` is a pairing of windows. A normal decomposition `P = L ⊕ T` gives the normal
decomposition `P^* = L^⊥ ⊕ T^⊥` of `Q^∨`, with `L^⊥ ≅ T^*` and `T^⊥ ≅ L^*`
(`Submodule.NormalDecomposition.dual`). -/
noncomputable def dual : F.Window (Dual S P) where
  submodule := W.submodule.dualFiltration I
  nonempty_normalDecomposition :=
    have := W.finite
    have := W.projective
    W.nonempty_normalDecomposition.map fun D ↦ D.dual
  finite :=
    have := W.finite
    have := W.projective
    inferInstance
  projective :=
    have := W.finite
    have := W.projective
    inferInstance
  frobenius := W.dualFrobenius
  divFrobenius := W.dualDivFrobenius
  divFrobenius_smul := W.dualDivFrobenius_smul
  span_range_divFrobenius := W.span_range_dualDivFrobenius

/-- The filtration of the dual window is the dual filtration `Q^∨ = {φ | φ Q ⊆ I}`. -/
@[simp]
theorem dual_submodule : W.dual.submodule = W.submodule.dualFiltration I :=
  (rfl)

/-- The Frobenius of the dual window is `F^∨`. -/
@[simp]
theorem dual_frobenius : W.dual.frobenius = W.dualFrobenius :=
  (rfl)

/-- The divided Frobenius of the dual window is `F₁^∨`. -/
@[simp]
theorem dual_divFrobenius (φ : W.dual.submodule) :
    W.dual.divFrobenius φ = W.dualDivFrobenius ⟨φ, W.dual_submodule ▸ φ.property⟩ :=
  (rfl)

/-- The dual window is the only window structure on `P^*` with filtration `Q^∨` whose divided
Frobenius pairs with `F₁` through `σ₁`, that is, `(F₁' φ) (F₁ x) = σ₁ (φ x)` for `φ ∈ Q^∨` and
`x ∈ Q`. -/
theorem eq_dual {W' : F.Window (Dual S P)} (hQ : W'.submodule = W.submodule.dualFiltration I)
    (h : ∀ (φ : W'.submodule) (x : W.submodule), W'.divFrobenius φ (W.divFrobenius x) =
      F.divFrobenius ⟨(φ : Dual S P) x, mem_dualFiltration.1 (hQ.le φ.property) x x.property⟩) :
    W' = W.dual :=
  Window.ext hQ fun φ hφ ↦ W.linearMap_ext_divFrobenius fun x ↦ by
    rw [h, dual_divFrobenius, dualDivFrobenius_apply_divFrobenius]

end Dual

/-! ### Biduality -/

section Biduality

/-- **Biduality**, forward direction: the evaluation map `P → P^**` is a homomorphism from a
window to its double dual. It is an isomorphism, with inverse the homomorphism
`TauCeti.RelativeDisplayFrame.Window.ofDualDual`
(`TauCeti.RelativeDisplayFrame.Window.ofDualDual_comp_toDualDual`,
`TauCeti.RelativeDisplayFrame.Window.toDualDual_comp_ofDualDual`). -/
noncomputable def toDualDual : Hom W W.dual.dual where
  toLinearMap := Dual.eval S P
  map_mem' x hx := by
    simp only [dual_submodule, mem_dualFiltration, Dual.eval_apply]
    exact fun φ hφ ↦ hφ x hx
  map_divFrobenius' x := W.dual.linearMap_ext_divFrobenius fun φ ↦ by
    rw [dual_divFrobenius W.dual, dualDivFrobenius_apply_divFrobenius]
    simp

/-- `toDualDual` is evaluation. -/
@[simp]
theorem toDualDual_apply (x : P) (φ : Dual S P) : W.toDualDual x φ = φ x :=
  (rfl)

/-- **Biduality**, backward direction: the inverse of the evaluation map is a homomorphism from the
double dual of a window to the window. An element `x` with `φ x ∈ I` for every `φ ∈ Q^∨` lies in
`Q` (`Submodule.NormalDecomposition.mem_iff_forall_mem_dualFiltration`). -/
noncomputable def ofDualDual : Hom W.dual.dual W :=
  have := W.finite
  have := W.projective
  { toLinearMap := (evalEquiv S P).symm.toLinearMap
    map_mem' Φ hΦ := (W.nonempty_normalDecomposition.some.mem_iff_forall_mem_dualFiltration).2
      fun φ hφ ↦ by simpa using mem_dualFiltration.1 hΦ φ hφ
    map_divFrobenius' Φ := by
      apply (evalEquiv S P).injective
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact (W.toDualDual.map_divFrobenius _).symm.trans (congrArg W.dual.dual.divFrobenius
        (Subtype.ext ((evalEquiv S P).apply_symm_apply Φ))) }

/-- `φ (ofDualDual Φ) = Φ φ`: `ofDualDual` inverts evaluation. -/
@[simp]
theorem apply_ofDualDual (Φ : Dual S (Dual S P)) (φ : Dual S P) : φ (W.ofDualDual Φ) = Φ φ :=
  have := W.finite
  have := W.projective
  apply_evalEquiv_symm_apply S P φ Φ

/-- `ofDualDual` inverts `toDualDual`. -/
@[simp]
theorem ofDualDual_toDualDual (x : P) : W.ofDualDual (W.toDualDual x) = x :=
  have := W.finite
  have := W.projective
  (evalEquiv S P).symm_apply_apply x

/-- `toDualDual` inverts `ofDualDual`. -/
@[simp]
theorem toDualDual_ofDualDual (Φ : Dual S (Dual S P)) : W.toDualDual (W.ofDualDual Φ) = Φ :=
  have := W.finite
  have := W.projective
  (evalEquiv S P).apply_symm_apply Φ

/-- Biduality: `ofDualDual` is a left inverse of `toDualDual`. -/
@[simp]
theorem ofDualDual_comp_toDualDual : W.ofDualDual.comp W.toDualDual = Hom.id W :=
  Hom.ext fun x ↦ by simp

/-- Biduality: `ofDualDual` is a right inverse of `toDualDual`. -/
@[simp]
theorem toDualDual_comp_ofDualDual : W.toDualDual.comp W.ofDualDual = Hom.id W.dual.dual :=
  Hom.ext fun Φ ↦ by simp

end Biduality

end Window

/-- The dual of the frame `(S, I, σ, σ₁)`, as a window over itself, has filtration `Q^∨ = P^*`: a
functional `φ` on `S` sends `a ∈ I` to `a φ 1 ∈ I`. Duality exchanges `P / Q = S / I` and
`P / Q = 0`. -/
theorem toWindow_dual_submodule {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S]
    [Algebra O S] {I : Ideal S} (F : RelativeDisplayFrame π q I) :
    F.toWindow.dual.submodule = ⊤ :=
  eq_top_iff.2 fun φ _ ↦ mem_dualFiltration.2 fun a ha ↦ by
    rw [← mul_one a, ← smul_eq_mul, map_smul, smul_eq_mul]
    exact I.mul_mem_right _ (F.toWindow_submodule ▸ ha)

end RelativeDisplayFrame

end TauCeti
