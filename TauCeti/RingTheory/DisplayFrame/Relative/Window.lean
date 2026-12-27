/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.DisplayFrame.NormalPair
public import TauCeti.RingTheory.DisplayFrame.Relative.Basic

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

The frame itself is a window `(S, I, σ, σ₁)` of rank `1` with `P / Q = S / I`
(`TauCeti.RelativeDisplayFrame.toWindow`); for `O = ℤ_p` and the Witt frame it is the display of
the formal multiplicative group.

## Main definitions

* `TauCeti.RelativeDisplayFrame.Window F P`: the window structures on an `S`-module `P` over an
  `O`-frame `F`.
* `TauCeti.RelativeDisplayFrame.Window.Hom`: window homomorphisms with `O`-bilinear composition.
* `TauCeti.RelativeDisplayFrame.toWindow`: the frame `(S, I, σ, σ₁)` as a window over itself.

## Main results

* `TauCeti.RelativeDisplayFrame.Window.frobenius_eq_constant_smul`: `F x = θ • F₁ x` for `x ∈ Q`.
* `TauCeti.RelativeDisplayFrame.Window.ext`: a window is determined by `Q` and `F₁`.
* `TauCeti.RelativeDisplayFrame.Window.linearMap_ext_divFrobenius`: a linear map out of `P` is
  determined by its values on the image of `F₁`.
* `TauCeti.RelativeDisplayFrame.Window.Hom.map_frobenius`: homomorphisms of windows commute with
  the Frobenius.

## References

* T. Ahsendorf, C. Cheng and T. Zink, *`O`-displays and `π`-divisible formal `O`-modules*,
  J. Algebra 457 (2016), §3.
* A. Mihatsch, *Relative unitary RZ-spaces and the arithmetic fundamental lemma*,
  [arXiv:1611.06520v2](https://arxiv.org/pdf/1611.06520v2), Part III, §11.1,
  Definition 11.1, pp. 41–42.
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

/-- Linear maps out of `P` agreeing on the image of the divided Frobenius are equal, since this
image generates `P`. -/
theorem linearMap_ext_divFrobenius {M : Type*} [AddCommMonoid M] [Module S M] {g g' : P →ₗ[S] M}
    (h : ∀ x, g (W.divFrobenius x) = g' (W.divFrobenius x)) : g = g' :=
  LinearMap.ext_on_range W.span_range_divFrobenius h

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

instance : Zero (Hom W W') where
  zero :=
    { toLinearMap := 0
      map_mem' := fun _ _ ↦ W'.submodule.zero_mem
      map_divFrobenius' := fun _ ↦ by
        simp only [LinearMap.zero_apply, ← ZeroMemClass.zero_def, map_zero] }

instance : Add (Hom W W') where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_mem' := fun _ hx ↦ W'.submodule.add_mem (f.map_mem hx) (g.map_mem hx)
      map_divFrobenius' := fun x ↦ by
        -- The input is a subtype constructor, so rewriting with map_add cannot match.
        -- Apply it to the two filtered elements whose sum has that pointwise value.
        refine (map_add W'.divFrobenius ⟨f x, f.map_mem x.property⟩
          ⟨g x, g.map_mem x.property⟩).trans ?_
        simp [map_divFrobenius] }

instance : Neg (Hom W W') where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_mem' := fun _ hx ↦ W'.submodule.neg_mem (f.map_mem hx)
      map_divFrobenius' := fun x ↦ by
        -- As for addition, the subtype constructor hides the negation from rewriting.
        refine (map_neg W'.divFrobenius ⟨f x, f.map_mem x.property⟩).trans ?_
        simp [map_divFrobenius] }

instance : Sub (Hom W W') where
  sub f g := f + -g

/-- Scalars from the coefficient ring act through the structure map of the frame. -/
instance : SMul O (Hom W W') where
  smul a f :=
    { toLinearMap := algebraMap O S a • f.toLinearMap
      map_mem' := fun _ hx ↦ W'.submodule.smul_mem _ (f.map_mem hx)
      map_divFrobenius' := fun x ↦ by
        refine (W'.divFrobenius.map_smulₛₗ (algebraMap O S a)
          ⟨f x, f.map_mem x.property⟩).trans ?_
        simp [map_divFrobenius] }

instance : SMul ℕ (Hom W W') where
  smul n f := (n : O) • f

instance : SMul ℤ (Hom W W') where
  smul n f := (n : O) • f

theorem toLinearMap_injective : Function.Injective (Hom.toLinearMap (W := W) (W' := W')) :=
  fun _ _ h ↦ ext (LinearMap.congr_fun h)

@[simp] theorem toLinearMap_zero : (0 : Hom W W').toLinearMap = 0 := (rfl)

@[simp] theorem toLinearMap_add (f g : Hom W W') :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := (rfl)

@[simp] theorem toLinearMap_neg (f : Hom W W') : (-f).toLinearMap = -f.toLinearMap := (rfl)

@[simp] theorem toLinearMap_sub (f g : Hom W W') :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by
  have sub_def : f - g = f + -g := rfl
  rw [sub_def, toLinearMap_add, toLinearMap_neg, sub_eq_add_neg]

@[simp] theorem toLinearMap_smul (a : O) (f : Hom W W') :
    (a • f).toLinearMap = algebraMap O S a • f.toLinearMap := (rfl)

@[simp] theorem toLinearMap_nsmul (n : ℕ) (f : Hom W W') :
    (n • f).toLinearMap = n • f.toLinearMap := by
  have nsmul_def : n • f = (n : O) • f := rfl
  rw [nsmul_def, toLinearMap_smul, map_natCast, Nat.cast_smul_eq_nsmul]

@[simp] theorem toLinearMap_zsmul (n : ℤ) (f : Hom W W') :
    (n • f).toLinearMap = n • f.toLinearMap := by
  have zsmul_def : n • f = (n : O) • f := rfl
  rw [zsmul_def, toLinearMap_smul, map_intCast, Int.cast_smul_eq_zsmul]

instance : AddCommGroup (Hom W W') :=
  toLinearMap_injective.addCommGroup _ toLinearMap_zero toLinearMap_add toLinearMap_neg
    toLinearMap_sub (fun f n ↦ toLinearMap_nsmul n f) (fun f n ↦ toLinearMap_zsmul n f)

@[simp] theorem coe_zero : ⇑(0 : Hom W W') = 0 := (rfl)

@[simp] theorem coe_add (f g : Hom W W') : ⇑(f + g) = ⇑f + ⇑g := (rfl)

@[simp] theorem coe_neg (f : Hom W W') : ⇑(-f) = -⇑f := (rfl)

@[simp] theorem coe_sub (f g : Hom W W') : ⇑(f - g) = ⇑f - ⇑g := by
  simp [sub_eq_add_neg]

@[simp] theorem coe_smul (a : O) (f : Hom W W') : ⇑(a • f) = algebraMap O S a • ⇑f := (rfl)

@[simp] theorem zero_apply (x : P) : (0 : Hom W W') x = 0 := (rfl)

@[simp] theorem add_apply (f g : Hom W W') (x : P) : (f + g) x = f x + g x := (rfl)

@[simp] theorem neg_apply (f : Hom W W') (x : P) : (-f) x = -f x := (rfl)

@[simp] theorem sub_apply (f g : Hom W W') (x : P) : (f - g) x = f x - g x := by
  simp [sub_eq_add_neg]

@[simp] theorem smul_apply (a : O) (f : Hom W W') (x : P) :
    (a • f) x = algebraMap O S a • f x := (rfl)

@[simp] theorem nsmul_apply (n : ℕ) (f : Hom W W') (x : P) : (n • f) x = n • f x := by
  simpa only [LinearMap.smul_apply, coe_toLinearMap] using
    LinearMap.congr_fun (toLinearMap_nsmul n f) x

@[simp] theorem zsmul_apply (n : ℤ) (f : Hom W W') (x : P) : (n • f) x = n • f x := by
  simpa only [LinearMap.smul_apply, coe_toLinearMap] using
    LinearMap.congr_fun (toLinearMap_zsmul n f) x

/-- Window homomorphisms form a module over the coefficient ring of the frame. -/
instance : Module O (Hom W W') where
  one_smul f := ext fun x ↦ by simp
  mul_smul a b f := ext fun x ↦ by simp [mul_smul]
  smul_zero a := ext fun x ↦ by simp
  smul_add a f g := ext fun x ↦ by simp [smul_add]
  add_smul a b f := ext fun x ↦ by simp [add_smul]
  zero_smul f := ext fun x ↦ by simp

@[simp] theorem zero_comp (f : Hom W W') :
    (0 : Hom W' W'').comp f = 0 :=
  ext fun x ↦ by simp

@[simp] theorem comp_zero (g : Hom W' W'') :
    g.comp (0 : Hom W W') = 0 :=
  ext fun x ↦ by simp

@[simp] theorem add_comp (g h : Hom W' W'') (f : Hom W W') :
    (g + h).comp f = g.comp f + h.comp f :=
  ext fun x ↦ by simp

@[simp] theorem comp_add (g : Hom W' W'') (f h : Hom W W') :
    g.comp (f + h) = g.comp f + g.comp h :=
  ext fun x ↦ by simp

@[simp] theorem neg_comp (g : Hom W' W'') (f : Hom W W') :
    (-g).comp f = -g.comp f :=
  ext fun x ↦ by simp

@[simp] theorem comp_neg (g : Hom W' W'') (f : Hom W W') :
    g.comp (-f) = -g.comp f :=
  ext fun x ↦ by simp

@[simp] theorem sub_comp (g h : Hom W' W'') (f : Hom W W') :
    (g - h).comp f = g.comp f - h.comp f :=
  ext fun x ↦ by simp

@[simp] theorem comp_sub (g : Hom W' W'') (f h : Hom W W') :
    g.comp (f - h) = g.comp f - g.comp h :=
  ext fun x ↦ by simp

@[simp] theorem smul_comp (a : O) (g : Hom W' W'') (f : Hom W W') :
    (a • g).comp f = a • g.comp f :=
  ext fun x ↦ by simp

@[simp] theorem comp_smul (a : O) (g : Hom W' W'') (f : Hom W W') :
    g.comp (a • f) = a • g.comp f :=
  ext fun x ↦ by simp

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
