/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.DisplayFrame.NormalPair
public import TauCeti.RingTheory.DisplayFrame.Relative.Basic
import TauCeti.RingTheory.Flat.LocallyFree

/-!
# Windows over `O`-frames

Let `(S, I, σ, σ₁)` be an `O`-frame (`TauCeti.RelativeDisplayFrame`). A *window* over it is a
quadruple `(P, Q, F, F₁)`: a finitely generated projective `S`-module `P`, a submodule `Q` of `P`
with a normal decomposition `P = L ⊕ T`, `Q = L ⊕ I T` (`Submodule.NormalDecomposition`), and
`σ`-semilinear maps `F : P → P` and `F₁ : Q → P` such that `F₁ (a x) = σ₁ a • F x` for `a ∈ I` and
`x ∈ P`, and such that the image of `F₁` generates `P` (`TauCeti.RelativeDisplayFrame.Window`).
Over the Witt `O`-frame of an `O`-algebra `R` in which `π` is nilpotent, windows are the
`O`-displays over `R`, and nilpotent ones correspond to strict formal `O`-modules: the rank of `P`
is the relative height and the rank of `P / Q` the dimension.

A normal decomposition gives `I P ⊆ Q` (`TauCeti.RelativeDisplayFrame.Window.smul_top_le`), so
`F₁ (a x)` is defined. On `Q` the Frobenius is the frame constant times the divided Frobenius,
`F x = θ • F₁ x` (`TauCeti.RelativeDisplayFrame.Window.frobenius_eq_constant_smul`), and on all of
`P` it is recovered from `F₁` through `σ₁ a • F x = F₁ (a x)`, since the values of `σ₁` generate
`S`. So a window is determined by `Q` and `F₁` (`TauCeti.RelativeDisplayFrame.Window.ext`), and
a linear map carrying `Q` into `Q'` and commuting with the divided Frobenius commutes with the
Frobenius (`TauCeti.RelativeDisplayFrame.Window.Hom.map_frobenius`); these are the homomorphisms
of windows (`TauCeti.RelativeDisplayFrame.Window.Hom`).

Linear maps out of `P` are described by `F` and `F₁`: for `σ`-semilinear maps `α : Q → N` and
`β : P → N` with `α (a x) = σ₁ a • β x` there is a unique linear map `k : P → N` with `k ∘ F₁ = α`,
and then `k ∘ F = β` (`TauCeti.RelativeDisplayFrame.Window.lift`). Equivalently, for a normal
decomposition `P = L ⊕ T` the linearization `σ^* L ⊕ σ^* T → P` of `(F₁, F)` is an isomorphism: it
is onto because the image of `F₁` generates `P`, and `σ^* P` has the rank of `P` at every maximal
ideal because `σ` fixes the maximal ideals. This is how the operators of the dual window are
defined.

The frame itself is a window `(S, I, σ, σ₁)` of rank `1` with `P / Q = S / I`
(`TauCeti.RelativeDisplayFrame.toWindow`); for `O = ℤ_p` and the Witt frame it is the display of
the formal multiplicative group.

## Main definitions

* `TauCeti.RelativeDisplayFrame.Window F P`: the window structures on an `S`-module `P` over an
  `O`-frame `F`.
* `TauCeti.RelativeDisplayFrame.Window.lift`: the linear map out of `P` with prescribed
  compositions with `F₁` and `F`.
* `TauCeti.RelativeDisplayFrame.Window.Hom`: homomorphisms of windows, with `id` and `comp`.
* `TauCeti.RelativeDisplayFrame.toWindow`: the frame `(S, I, σ, σ₁)` as a window over itself.

## Main results

* `TauCeti.RelativeDisplayFrame.Window.frobenius_eq_constant_smul`: `F x = θ • F₁ x` for `x ∈ Q`.
* `TauCeti.RelativeDisplayFrame.Window.ext`: a window is determined by `Q` and `F₁`.
* `TauCeti.RelativeDisplayFrame.Window.existsUnique_lift`,
  `TauCeti.RelativeDisplayFrame.Window.lift_divFrobenius`,
  `TauCeti.RelativeDisplayFrame.Window.lift_frobenius`: the universal property of `(F₁, F)`.
* `TauCeti.RelativeDisplayFrame.Window.Hom.map_frobenius`: homomorphisms of windows commute with
  the Frobenius.

## References

* T. Ahsendorf, C. Cheng and T. Zink, *`O`-displays and `π`-divisible formal `O`-modules*,
  J. Algebra 457 (2016), §3.
* A. Mihatsch, *Relative unitary RZ-spaces and the arithmetic fundamental lemma*,
  [arXiv:1611.06520v2](https://arxiv.org/pdf/1611.06520v2), Part III, §11.1,
  Definition 11.1, pp. 41–42.
* E. Lau, *Frames and finite group schemes over complete regular local rings*, Doc. Math. 15
  (2010), §2, for windows over frames and their normal decompositions.
-/

public section

universe u v w w'

namespace TauCeti

namespace RelativeDisplayFrame

variable {O : Type u} [CommRing O] {π : O} {q : ℕ} {S : Type v} [CommRing S] [Algebra O S]
  {I : Ideal S} (F : RelativeDisplayFrame π q I)

/-- A *window* over an `O`-frame `(S, I, σ, σ₁)` on an `S`-module `P`: a submodule `Q` of `P` with a
normal decomposition `P = L ⊕ T`, `Q = L ⊕ I T`, and `σ`-semilinear maps `F : P → P` and
`F₁ : Q → P` with `F₁ (a x) = σ₁ a • F x` for `a ∈ I`, `x ∈ P`, whose image generates `P`; the
module `P` is finitely generated and projective (Ahsendorf–Cheng–Zink, §3). The normal
decomposition is a property of `Q`, not part of the data. -/
structure Window (P : Type w) [AddCommGroup P] [Module S P] where
  /-- The submodule `Q`. -/
  submodule : Submodule S P
  /-- `Q` has a normal decomposition. -/
  nonempty_normalDecomposition : Nonempty (submodule.NormalDecomposition I)
  /-- `P` is finitely generated. -/
  finite : Module.Finite S P
  /-- `P` is projective. -/
  projective : Module.Projective S P
  /-- The Frobenius `F : P → P`, semilinear over `σ`. -/
  frobenius : P →ₛₗ[(F.frobenius : S →+* S)] P
  /-- The divided Frobenius `F₁ : Q → P`, semilinear over `σ`. -/
  divFrobenius : submodule →ₛₗ[(F.frobenius : S →+* S)] P
  /-- `F₁ (a x) = σ₁ a • F x` for `a ∈ I` and `x ∈ P`. -/
  divFrobenius_smul (a : I) (x : P) (h : (a : S) • x ∈ submodule) :
    divFrobenius ⟨(a : S) • x, h⟩ = F.divFrobenius a • frobenius x
  /-- The image of `F₁` generates `P`. -/
  span_range_divFrobenius : Submodule.span S (Set.range divFrobenius) = ⊤

namespace Window

variable {F} {P : Type w} [AddCommGroup P] [Module S P] (W : F.Window P)

/-- The submodule `Q` of a window contains `I P`. -/
theorem smul_top_le : I • (⊤ : Submodule S P) ≤ W.submodule :=
  W.nonempty_normalDecomposition.some.smul_top_le

/-- `a x ∈ Q` for `a ∈ I` and `x ∈ P`. -/
theorem smul_mem {a : S} (ha : a ∈ I) (x : P) : a • x ∈ W.submodule :=
  W.smul_top_le (Submodule.smul_mem_smul ha Submodule.mem_top)

/-- On `Q` the Frobenius is the frame constant times the divided Frobenius: `F x = θ • F₁ x`. -/
theorem frobenius_eq_constant_smul (x : W.submodule) :
    W.frobenius x = F.constant • W.divFrobenius x := by
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  calc F.divFrobenius a • W.frobenius x = W.divFrobenius ((a : S) • x) :=
        (W.divFrobenius_smul a x ((a : S) • x).property).symm
    _ = F.frobenius a • W.divFrobenius x := W.divFrobenius.map_smulₛₗ _ _
    _ = F.constant • F.divFrobenius a • W.divFrobenius x := by
        simp [F.frobenius_eq_constant_mul, mul_smul]
    _ = F.divFrobenius a • F.constant • W.divFrobenius x := smul_comm _ _ _

/-- Two windows on `P` with the same submodule `Q` and the same divided Frobenius are equal: the
Frobenius is determined by the divided Frobenius through `σ₁ a • F x = F₁ (a x)` for `a ∈ I`. -/
@[ext (iff := false)]
theorem ext {W W' : F.Window P} (hQ : W.submodule = W'.submodule)
    (h : ∀ x (hx : x ∈ W.submodule), W.divFrobenius ⟨x, hx⟩ = W'.divFrobenius ⟨x, hQ ▸ hx⟩) :
    W = W' := by
  obtain ⟨Q, hQd, _, _, Fr, Fr₁, hFr, _⟩ := W
  obtain ⟨Q', _, _, _, Fr', Fr₁', hFr', _⟩ := W'
  obtain rfl : Q = Q' := hQ
  obtain rfl : Fr₁ = Fr₁' := LinearMap.ext fun x ↦ h x x.property
  obtain rfl : Fr = Fr' := LinearMap.ext fun x ↦ F.eq_of_forall_divFrobenius_smul_eq fun a ↦ by
    have hx : (a : S) • x ∈ Q :=
      hQd.some.smul_top_le (Submodule.smul_mem_smul a.property Submodule.mem_top)
    rw [← hFr a x hx, ← hFr' a x hx]
  rfl

section Lift

variable {N : Type*} [AddCommGroup N] [Module S N]

/-- **Linear maps out of a window.** Let `α : Q → N` and `β : P → N` be `σ`-semilinear maps with
`α (a x) = σ₁ a • β x` for `a ∈ I` and `x ∈ P`, the relation between `F₁` and `F`. Then there is a
unique linear map `k : P → N` with `k ∘ F₁ = α`; it also satisfies `k ∘ F = β`
(`TauCeti.RelativeDisplayFrame.Window.lift_frobenius`).

Uniqueness holds because the image of `F₁` generates `P`. For existence, a normal decomposition
`P = L ⊕ T` gives the `σ`-semilinear map `x ↦ F₁ (x_L) + F (x_T)`, whose image generates `P`; since
`σ` fixes every maximal ideal (`TauCeti.RelativeDisplayFrame.comap_frobenius_eq_of_isMaximal`), its
linearization `σ^* P → P` is a surjection between finite projective modules of the same rank,
hence an isomorphism (`LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq`). -/
theorem existsUnique_lift (α : W.submodule →ₛₗ[(F.frobenius : S →+* S)] N)
    (β : P →ₛₗ[(F.frobenius : S →+* S)] N)
    (h : ∀ (a : I) (x : P) (hx : (a : S) • x ∈ W.submodule),
      α ⟨(a : S) • x, hx⟩ = F.divFrobenius a • β x) :
    ∃! k : P →ₗ[S] N, ∀ x, k (W.divFrobenius x) = α x := by
  obtain ⟨D⟩ := W.nonempty_normalDecomposition
  have := W.finite
  have := W.projective
  let pL : P →ₗ[S] W.submodule :=
    Submodule.inclusion D.L_le ∘ₗ D.L.projectionOnto D.T D.isCompl
  let pT : P →ₗ[S] P := D.T.projection D.L D.isCompl.symm
  have hpL (x : P) (hx : x ∈ D.L) : pL x = ⟨x, D.L_le hx⟩ := by
    ext
    simp [pL, Submodule.projectionOnto_apply_of_mem_left _ hx]
  have hpT (x : P) (hx : x ∈ D.T) : pT x = x :=
    Submodule.projection_apply_of_mem_left _ hx
  have hpL' (x : P) (hx : x ∈ D.T) : pL x = 0 := by
    simp [pL, Submodule.projectionOnto_apply_of_mem_right _ hx]
  have hpT' (x : P) (hx : x ∈ D.L) : pT x = 0 :=
    Submodule.projection_apply_of_mem_right _ hx
  let g : P →ₛₗ[(F.frobenius : S →+* S)] P := W.divFrobenius ∘ₛₗ pL + W.frobenius ∘ₛₗ pT
  have hgL (x : P) (hx : x ∈ D.L) : g x = W.divFrobenius ⟨x, D.L_le hx⟩ := by
    simp [g, hpL x hx, hpT' x hx]
  have hgT (x : P) (hx : x ∈ D.T) : g x = W.frobenius x := by
    simp [g, hpL' x hx, hpT x hx]
  -- The image of `F₁` lies in the span of the image of `g`, which therefore generates `P`.
  have hg : Submodule.span S (Set.range g) = ⊤ := by
    set G := Submodule.span S (Set.range g)
    have hmem : G.mkQ ∘ₛₗ W.divFrobenius = 0 :=
      D.semilinearMap_ext (fun x hx ↦ ?_) fun a ha t ht ↦ ?_
    · rw [eq_top_iff, ← W.span_range_divFrobenius, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero G).mp (LinearMap.congr_fun hmem x)
    · simpa [← hgL x hx] using Submodule.subset_span (Set.mem_range_self (f := g) x)
    · have := G.smul_mem (F.divFrobenius ⟨a, ha⟩) (Submodule.subset_span (Set.mem_range_self t))
      rw [hgT t ht, ← W.divFrobenius_smul ⟨a, ha⟩ t] at this
      simpa using this
  have hrank (𝔪 : Ideal S) [𝔪.IsMaximal] : Module.rankAtStalk P
      (PrimeSpectrum.comap (F.frobenius : S →+* S) ⟨𝔪, inferInstance⟩) =
        Module.rankAtStalk P ⟨𝔪, inferInstance⟩ :=
    congrArg _ (PrimeSpectrum.ext (F.comap_frobenius_eq_of_isMaximal 𝔪))
  obtain ⟨k, hk, -⟩ :=
    LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq hg hrank (α ∘ₛₗ pL + β ∘ₛₗ pT)
  have hkα : k ∘ₛₗ W.divFrobenius = α := by
    refine D.semilinearMap_ext (fun x hx ↦ ?_) fun a ha t ht ↦ ?_
    · simpa [hgL x hx, hpL x hx, hpT' x hx] using LinearMap.congr_fun hk x
    · have h₁ := LinearMap.congr_fun hk t
      simp only [LinearMap.coe_comp, Function.comp_apply, hgT t ht, LinearMap.add_apply, hpL' t ht,
        map_zero, hpT t ht, zero_add] at h₁
      simp [W.divFrobenius_smul ⟨a, ha⟩ t, h₁, h ⟨a, ha⟩ t]
  refine ⟨k, fun x ↦ LinearMap.congr_fun hkα x, fun k' hk' ↦ ?_⟩
  exact LinearMap.ext_on_range W.span_range_divFrobenius fun x ↦
    (hk' x).trans (LinearMap.congr_fun hkα x).symm

/-- The linear map `k : P → N` with `k ∘ F₁ = α` and `k ∘ F = β` induced by `σ`-semilinear maps
`α : Q → N` and `β : P → N` with `α (a x) = σ₁ a • β x`
(`TauCeti.RelativeDisplayFrame.Window.existsUnique_lift`). -/
noncomputable def lift (α : W.submodule →ₛₗ[(F.frobenius : S →+* S)] N)
    (β : P →ₛₗ[(F.frobenius : S →+* S)] N)
    (h : ∀ (a : I) (x : P) (hx : (a : S) • x ∈ W.submodule),
      α ⟨(a : S) • x, hx⟩ = F.divFrobenius a • β x) : P →ₗ[S] N :=
  (W.existsUnique_lift α β h).exists.choose

variable (α : W.submodule →ₛₗ[(F.frobenius : S →+* S)] N) (β : P →ₛₗ[(F.frobenius : S →+* S)] N)
  (h : ∀ (a : I) (x : P) (hx : (a : S) • x ∈ W.submodule),
    α ⟨(a : S) • x, hx⟩ = F.divFrobenius a • β x)

@[simp]
theorem lift_divFrobenius (x : W.submodule) : W.lift α β h (W.divFrobenius x) = α x :=
  (W.existsUnique_lift α β h).exists.choose_spec x

@[simp]
theorem lift_frobenius (x : P) : W.lift α β h (W.frobenius x) = β x := by
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  have hx := W.smul_mem a.property x
  rw [← map_smul, ← W.divFrobenius_smul a x hx, lift_divFrobenius, h a x hx]

/-- `TauCeti.RelativeDisplayFrame.Window.lift` is the only linear map `k` with `k ∘ F₁ = α`. -/
theorem eq_lift {k : P →ₗ[S] N} (hk : ∀ x, k (W.divFrobenius x) = α x) : k = W.lift α β h :=
  (W.existsUnique_lift α β h).unique hk (W.lift_divFrobenius α β h)

end Lift

/-- A *homomorphism of windows* `(P, Q, F, F₁) → (P', Q', F', F₁')`: an `S`-linear map `g : P → P'`
with `g Q ⊆ Q'` and `F₁' ∘ g = g ∘ F₁` on `Q`. It then commutes with the Frobenius
(`TauCeti.RelativeDisplayFrame.Window.Hom.map_frobenius`). -/
structure Hom {P' : Type w'} [AddCommGroup P'] [Module S P'] (W : F.Window P)
    (W' : F.Window P') extends P →ₗ[S] P' where
  /-- `g` carries `Q` into `Q'`. -/
  map_mem' : ∀ x ∈ W.submodule, toLinearMap x ∈ W'.submodule
  /-- `F₁' ∘ g = g ∘ F₁` on `Q`. -/
  map_divFrobenius' (x : W.submodule) :
    W'.divFrobenius ⟨toLinearMap x, map_mem' x x.property⟩ = toLinearMap (W.divFrobenius x)

namespace Hom

variable {W} {P' : Type w'} [AddCommGroup P'] [Module S P'] {W' : F.Window P'}

instance : FunLike (Hom W W') P P' where
  coe g := g.toFun
  coe_injective g g' h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := g
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := g'
    congr

instance : LinearMapClass (Hom W W') S P P' where
  map_add g := g.map_add'
  map_smulₛₗ g := g.map_smul'

@[simp]
theorem coe_toLinearMap (g : Hom W W') : ⇑g.toLinearMap = g :=
  (rfl)

@[simp]
theorem coe_mk (g : P →ₗ[S] P') (h₁ h₂) : ⇑(Hom.mk g h₁ h₂ : Hom W W') = g :=
  (rfl)

@[ext]
theorem ext {g g' : Hom W W'} (h : ∀ x, g x = g' x) : g = g' :=
  DFunLike.ext _ _ h

theorem map_mem (g : Hom W W') {x : P} (hx : x ∈ W.submodule) : g x ∈ W'.submodule :=
  g.map_mem' x hx

theorem map_divFrobenius (g : Hom W W') (x : W.submodule) :
    W'.divFrobenius ⟨g x, g.map_mem x.property⟩ = g (W.divFrobenius x) :=
  g.map_divFrobenius' x

/-- A homomorphism of windows commutes with the Frobenius. -/
@[simp]
theorem map_frobenius (g : Hom W W') (x : P) : g (W.frobenius x) = W'.frobenius (g x) := by
  refine F.eq_of_forall_divFrobenius_smul_eq fun a ↦ ?_
  have hx := W.smul_mem a.property x
  have hgx := W'.smul_mem a.property (g x)
  calc F.divFrobenius a • g (W.frobenius x) = g (F.divFrobenius a • W.frobenius x) :=
        (map_smul g _ _).symm
    _ = g (W.divFrobenius ⟨(a : S) • x, hx⟩) := by rw [W.divFrobenius_smul]
    _ = W'.divFrobenius ⟨g ((a : S) • x), g.map_mem hx⟩ := (g.map_divFrobenius _).symm
    _ = W'.divFrobenius ⟨(a : S) • g x, hgx⟩ := congrArg _ (Subtype.ext (map_smul g _ _))
    _ = F.divFrobenius a • W'.frobenius (g x) := W'.divFrobenius_smul a (g x) hgx

variable (W) in
/-- The identity homomorphism of a window. -/
protected def id : Hom W W where
  toLinearMap := LinearMap.id
  map_mem' _ hx := hx
  map_divFrobenius' _ := rfl

variable (W) in
@[simp]
theorem id_apply (x : P) : Hom.id W x = x :=
  (rfl)

variable {P'' : Type*} [AddCommGroup P''] [Module S P''] {W'' : F.Window P''}

/-- The composite of two homomorphisms of windows. -/
def comp (g' : Hom W' W'') (g : Hom W W') : Hom W W'' where
  toLinearMap := g'.toLinearMap ∘ₗ g.toLinearMap
  map_mem' _ hx := g'.map_mem (g.map_mem hx)
  map_divFrobenius' x := by
    simpa [map_divFrobenius] using g'.map_divFrobenius ⟨g x, g.map_mem x.property⟩

@[simp]
theorem comp_apply (g' : Hom W' W'') (g : Hom W W') (x : P) : g'.comp g x = g' (g x) :=
  (rfl)

@[simp]
theorem comp_id (g : Hom W W') : g.comp (Hom.id W) = g :=
  (rfl)

@[simp]
theorem id_comp (g : Hom W W') : (Hom.id W').comp g = g :=
  (rfl)

theorem comp_assoc {P''' : Type*} [AddCommGroup P'''] [Module S P'''] {W''' : F.Window P'''}
    (g'' : Hom W'' W''') (g' : Hom W' W'') (g : Hom W W') :
    (g''.comp g').comp g = g''.comp (g'.comp g) :=
  (rfl)

end Hom

end Window

/-- The frame `(S, I, σ, σ₁)` as a window over itself: `P = S`, `Q = I`, `F = σ` and `F₁ = σ₁`.
Its normal decomposition is `S = 0 ⊕ S`, so `P / Q = S / I`. -/
def toWindow : F.Window S where
  submodule := I
  nonempty_normalDecomposition := ⟨.ofIsCompl isCompl_bot_top <| by
    rw [bot_sup_eq, Ideal.smul_eq_mul, Ideal.mul_top]⟩
  finite := inferInstance
  projective := inferInstance
  frobenius := (F.frobenius : S →+* S).toSemilinearMap
  divFrobenius := F.divFrobenius
  divFrobenius_smul a x h := by
    rw [show (⟨(a : S) • x, h⟩ : I) = x • a from Subtype.ext (mul_comm _ _), F.divFrobenius_smul]
    simp [mul_comm]
  span_range_divFrobenius := F.span_range_divFrobenius

@[simp]
theorem toWindow_submodule : F.toWindow.submodule = I :=
  (rfl)

@[simp]
theorem toWindow_frobenius (s : S) : F.toWindow.frobenius s = F.frobenius s :=
  (rfl)

@[simp]
theorem toWindow_divFrobenius (a : S) (ha : a ∈ F.toWindow.submodule) :
    F.toWindow.divFrobenius ⟨a, ha⟩ = F.divFrobenius ⟨a, F.toWindow_submodule ▸ ha⟩ :=
  (rfl)

end RelativeDisplayFrame

end TauCeti
