/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Contractible

/-!
# Homotopy equivalences: path connectedness, products, and slices of a cylinder

A homotopy equivalence `e : X ≃ₕ Y` need not be surjective, so path connectedness of `Y` cannot be
read off from the image of a path in `X`. What replaces surjectivity is the trace of the
homotopy `e.toFun ∘ e.invFun ≃ id`: evaluated at a point `y`, it is a path from
`e.toFun (e.invFun y)` to `y`. Two points of `Y` are therefore joined to points in the image of
`e.toFun`, which are joined to each other because `X` is path connected.

This is the prerequisite for the base-point-free homotopy-group statements in
`TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv`, which need the target space to be path
connected before base-point change is available there. The file also records that the product
`ContinuousMap.HomotopyEquiv.prodCongr` of two homotopy equivalences acts componentwise, and that
the projection `X × Y → X` is a homotopy equivalence when `Y` is contractible.

Finally, the file records that a cylinder `X × [a, b]` is homotopy equivalent to `X`
through any of its slices `X × {t}`: the interval deforms linearly onto the point `t`. This is how
the two ends of a cylinder are seen to induce isomorphisms on homology.
In the same way, a product `X × E` with a real vector space `E` deforms onto its zero section
`X × {0}` by scaling the second factor.

It also records that inverting a homotopy equivalence twice gives it back, and that a left and
a right homotopy inverse of the same map are homotopic, so that a one-sided homotopy inverse of a
homotopy equivalence is automatically two-sided, that homotopy retracts compose, that
composing with a homotopy equivalence reflects homotopy, and that a map homotopic to a homotopy
equivalence is one too, with the same homotopy inverse.

## Main declarations

* `ContinuousMap.HomotopyEquiv.symm_symm`: the double inverse of a homotopy equivalence is itself.
* `ContinuousMap.HomotopyEquiv.nonempty` and `ContinuousMap.HomotopyEquiv.nonempty_iff`:
  nonemptiness is invariant under homotopy equivalence.
* `ContinuousMap.Homotopic.preconnectedSpace_of_comp_homotopic_id`,
  `ContinuousMap.Homotopic.connectedSpace_of_comp_homotopic_id`: (pre)connectedness passes to
  homotopy retracts.
* `ContinuousMap.HomotopyEquiv.preconnectedSpace`, `ContinuousMap.HomotopyEquiv.connectedSpace`:
  a space homotopy equivalent to a (pre)connected space is (pre)connected; the `_iff` forms say
  that homotopy equivalent spaces are simultaneously (pre)connected.
* `ContinuousMap.Homotopic.pathConnectedSpace_of_comp_homotopic_id`: path connectedness passes to
  homotopy retracts.
* `ContinuousMap.HomotopyEquiv.pathConnectedSpace`,
  `ContinuousMap.HomotopyEquiv.pathConnectedSpace_iff`: a space homotopy equivalent to a path
  connected space is path connected, so homotopy equivalent spaces are simultaneously path
  connected.
* `ContinuousMap.HomotopyEquiv.zerothHomotopyCongr`: a homotopy equivalence induces a bijection
  of the sets of path components.
* `ContinuousMap.HomotopyEquiv.prodCongr_apply`, `ContinuousMap.HomotopyEquiv.prodCongr_symm_apply`:
  the product of two homotopy equivalences and its homotopy inverse act componentwise.
* `ContinuousMap.HomotopyEquiv.piCongrRight_apply`,
  `ContinuousMap.HomotopyEquiv.piCongrRight_symm_apply`: the same for the product of a family of
  homotopy equivalences.
* `ContinuousMap.HomotopyEquiv.prodContractibleAt`: for `Y` contractible and any point `y` of `Y`,
  the inclusion of the slice `x ↦ (x, y)` is a homotopy equivalence `X ≃ₕ X × Y`, with homotopy
  inverse the projection.
* `ContinuousMap.HomotopyEquiv.prodContractible`: the homotopy equivalence `X × Y ≃ₕ X` given by
  the projection, for `Y` contractible.
* `ContinuousMap.HomotopyEquiv.prodIcc`: the slice `x ↦ (x, t)` is a homotopy equivalence
  `X ≃ₕ X × [a, b]`, with homotopy inverse the projection.
* `ContinuousMap.HomotopyEquiv.prodZeroSection`: for a real vector space `E`, the zero section
  `x ↦ (x, 0)` is a homotopy equivalence `X ≃ₕ X × E`, with homotopy inverse the projection.
* `ContinuousMap.Homotopic.homotopic_of_comp_homotopic_id`: a left and a right homotopy inverse
  of the same map are homotopic.
* `ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id`: a left homotopy inverse that
  has a left homotopy inverse itself is a right homotopy inverse.
* `ContinuousMap.Homotopic.comp_comp_comp_homotopic_id`: homotopy retracts compose.
* `ContinuousMap.HomotopyEquiv.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id`: a map is a
  left homotopy inverse of a homotopy equivalence if and only if it is a right homotopy inverse.
* `ContinuousMap.HomotopyEquiv.comp_homotopic_comp_iff`: composing with a homotopy equivalence
  preserves and reflects homotopy of maps.
* `ContinuousMap.HomotopyEquiv.ofHomotopic`: a map homotopic to a homotopy equivalence is a
  homotopy equivalence.
-/

public section

namespace ContinuousMap

open scoped ContinuousMap

variable {X Y Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- Inverting a homotopy equivalence twice gives it back. -/
@[simp]
theorem HomotopyEquiv.symm_symm (e : X ≃ₕ Y) : e.symm.symm = e :=
  rfl

/-- A space homotopy equivalent to a nonempty space is nonempty. -/
theorem HomotopyEquiv.nonempty [Nonempty X] (e : X ≃ₕ Y) : Nonempty Y :=
  ‹Nonempty X›.map e

/-- Homotopy equivalent spaces are simultaneously nonempty. -/
theorem HomotopyEquiv.nonempty_iff (e : X ≃ₕ Y) : Nonempty X ↔ Nonempty Y :=
  ⟨fun _ ↦ e.nonempty, fun _ ↦ e.symm.nonempty⟩

/-- **Preconnectedness passes to homotopy retracts.** If `g ∘ f ≃ id_X` for continuous maps
`f : C(X, Y)` and `g : C(Y, X)` and `Y` is preconnected, then `X` is preconnected. -/
theorem Homotopic.preconnectedSpace_of_comp_homotopic_id [PreconnectedSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    PreconnectedSpace X := by
  obtain ⟨H⟩ := h
  refine preconnectedSpace_iff_connectedComponent.2 fun x ↦ Set.eq_univ_of_forall fun y ↦ ?_
  -- Every point `z` is joined to `g (f z)` by the path `t ↦ H (t, z)`, and the range of `g` is
  -- preconnected, so `x` and `y` lie in the connected component of `g (f x)`.
  have hz (z : X) : z ∈ connectedComponent (g (f z)) :=
    pathComponent_subset_component _ ⟨H.evalAt z⟩
  have hg : Set.range g ⊆ connectedComponent (g (f x)) :=
    (isPreconnected_range g.continuous).subset_connectedComponent ⟨f x, rfl⟩
  rw [← connectedComponent_eq (hz x), connectedComponent_eq (hg ⟨f y, rfl⟩)]
  exact hz y

/-- **Connectedness passes to homotopy retracts.** If `g ∘ f ≃ id_X` for continuous maps
`f : C(X, Y)` and `g : C(Y, X)` and `Y` is connected, then `X` is connected. -/
theorem Homotopic.connectedSpace_of_comp_homotopic_id [ConnectedSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    ConnectedSpace X :=
  { toPreconnectedSpace := h.preconnectedSpace_of_comp_homotopic_id
    toNonempty := (inferInstance : Nonempty Y).map g }

/-- **Preconnectedness is a homotopy invariant.** A space homotopy equivalent to a preconnected
space is preconnected. -/
theorem HomotopyEquiv.preconnectedSpace [PreconnectedSpace X] (e : X ≃ₕ Y) :
    PreconnectedSpace Y :=
  e.right_inv.preconnectedSpace_of_comp_homotopic_id

/-- **Preconnectedness is preserved and reflected by homotopy equivalences.** -/
theorem HomotopyEquiv.preconnectedSpace_iff (e : X ≃ₕ Y) :
    PreconnectedSpace X ↔ PreconnectedSpace Y :=
  ⟨fun _ ↦ e.preconnectedSpace, fun _ ↦ e.symm.preconnectedSpace⟩

/-- **Connectedness is a homotopy invariant.** A space homotopy equivalent to a connected space
is connected. -/
theorem HomotopyEquiv.connectedSpace [ConnectedSpace X] (e : X ≃ₕ Y) : ConnectedSpace Y :=
  e.right_inv.connectedSpace_of_comp_homotopic_id

/-- **Connectedness is preserved and reflected by homotopy equivalences.** -/
theorem HomotopyEquiv.connectedSpace_iff (e : X ≃ₕ Y) : ConnectedSpace X ↔ ConnectedSpace Y :=
  ⟨fun _ ↦ e.connectedSpace, fun _ ↦ e.symm.connectedSpace⟩

/-- **Path connectedness passes to homotopy retracts.** If `g ∘ f ≃ id_X` for continuous maps
`f : C(X, Y)` and `g : C(Y, X)` and `Y` is path connected, then `X` is path connected. -/
theorem Homotopic.pathConnectedSpace_of_comp_homotopic_id [PathConnectedSpace Y]
    {f : C(X, Y)} {g : C(Y, X)} (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    PathConnectedSpace X where
  nonempty := (PathConnectedSpace.nonempty (X := Y)).map g
  joined x₀ x₁ :=
    -- Evaluating the homotopy `g ∘ f ≃ id` at `x` is a path from `g (f x)` to `x`.
    have trace (x : X) : Joined (g (f x)) x := ⟨h.some.evalAt x⟩
    ((trace x₀).symm.trans ((PathConnectedSpace.joined (f x₀) (f x₁)).map g.continuous)).trans
      (trace x₁)

/-- **Path connectedness is a homotopy invariant.** A space homotopy equivalent to a path
connected space is path connected. -/
theorem HomotopyEquiv.pathConnectedSpace [PathConnectedSpace X]
    (e : X ≃ₕ Y) : PathConnectedSpace Y :=
  e.right_inv.pathConnectedSpace_of_comp_homotopic_id

/-- **Path connectedness is preserved and reflected by homotopy equivalences.** -/
theorem HomotopyEquiv.pathConnectedSpace_iff (e : X ≃ₕ Y) :
    PathConnectedSpace X ↔ PathConnectedSpace Y :=
  ⟨fun _ ↦ e.pathConnectedSpace, fun _ ↦ e.symm.pathConnectedSpace⟩

/-- **The set of path components is a homotopy invariant.** A homotopy equivalence induces a
bijection of the sets of path components: the two composites are homotopic to the identity, so
they move each point within its path component. -/
def HomotopyEquiv.zerothHomotopyCongr (e : X ≃ₕ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := Quotient.map e fun _ _ h ↦ h.map e.toFun.continuous
  invFun := Quotient.map e.symm fun _ _ h ↦ h.map e.invFun.continuous
  left_inv c := Quotient.inductionOn c fun a ↦ Quotient.sound ⟨e.left_inv.some.evalAt a⟩
  right_inv c := Quotient.inductionOn c fun b ↦ Quotient.sound ⟨e.right_inv.some.evalAt b⟩

@[simp]
theorem HomotopyEquiv.zerothHomotopyCongr_mk (e : X ≃ₕ Y) (a : X) :
    e.zerothHomotopyCongr (.mk a) = .mk (e a) :=
  (rfl)

@[simp]
theorem HomotopyEquiv.zerothHomotopyCongr_symm_mk (e : X ≃ₕ Y) (b : Y) :
    e.zerothHomotopyCongr.symm (.mk b) = .mk (e.symm b) :=
  (rfl)

/-- The product of two homotopy equivalences acts componentwise. -/
@[simp]
theorem HomotopyEquiv.prodCongr_apply (h₁ : X ≃ₕ Y) (h₂ : Z ≃ₕ Z')
    (x : X × Z) : h₁.prodCongr h₂ x = (h₁ x.1, h₂ x.2) :=
  (rfl)

/-- The homotopy inverse of the product of two homotopy equivalences is the product of their
homotopy inverses, acting componentwise. -/
@[simp]
theorem HomotopyEquiv.prodCongr_symm_apply (h₁ : X ≃ₕ Y) (h₂ : Z ≃ₕ Z')
    (y : Y × Z') : (h₁.prodCongr h₂).symm y = (h₁.symm y.1, h₂.symm y.2) :=
  (rfl)

/-- The product of a family of homotopy equivalences acts coordinatewise. -/
@[simp]
theorem HomotopyEquiv.piCongrRight_apply {ι : Type*} {X' Y' : ι → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, TopologicalSpace (Y' i)] (h : ∀ i, X' i ≃ₕ Y' i)
    (x : ∀ i, X' i) (i : ι) : piCongrRight h x i = h i (x i) :=
  (rfl)

/-- The homotopy inverse of the product of a family of homotopy equivalences is the product of
their homotopy inverses, acting coordinatewise. -/
@[simp]
theorem HomotopyEquiv.piCongrRight_symm_apply {ι : Type*} {X' Y' : ι → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, TopologicalSpace (Y' i)] (h : ∀ i, X' i ≃ₕ Y' i)
    (y : ∀ i, Y' i) (i : ι) : (piCongrRight h).symm y i = (h i).symm (y i) :=
  (rfl)

variable (X) in
/-- **Each slice of a product with a contractible space is a homotopy equivalence.** For
contractible `Y` and a point `y` of `Y`, the inclusion of the slice `x ↦ (x, y)` is a homotopy
equivalence `X ≃ₕ X × Y`, with homotopy inverse the projection: a homotopy from the constant map
at `y` to the identity of `Y` moves the second coordinate. This homotopy need not fix the slice. -/
def HomotopyEquiv.prodContractibleAt [ContractibleSpace Y] (y : Y) : X ≃ₕ X × Y where
  toFun := (ContinuousMap.id X).prodMk (const X y)
  invFun := fst
  left_inv := Homotopic.refl _
  right_inv := by
    -- Projecting and then including the slice is `id × const y`, homotopic to `id × id`.
    have h := (Homotopic.refl (ContinuousMap.id X)).prodMap
      (homotopic_of_contractibleSpace (const Y y) (ContinuousMap.id Y))
    convert h using 1 <;> ext <;> rfl

/-- The slice homotopy equivalence sends `x` to `(x, y)`. -/
@[simp]
theorem HomotopyEquiv.prodContractibleAt_apply [ContractibleSpace Y] (y : Y) (x : X) :
    HomotopyEquiv.prodContractibleAt X y x = (x, y) :=
  (rfl)

/-- The homotopy inverse of the slice homotopy equivalence is the projection. -/
@[simp]
theorem HomotopyEquiv.prodContractibleAt_symm_apply [ContractibleSpace Y] (y : Y) (q : X × Y) :
    (HomotopyEquiv.prodContractibleAt X y).symm q = q.1 :=
  (rfl)

variable (X Y) in
/-- The projection `X × Y → X` is a homotopy equivalence when `Y` is contractible: its homotopy
inverse includes `X` at a point of `Y` to which `Y` contracts. -/
noncomputable def HomotopyEquiv.prodContractible [ContractibleSpace Y] :
    (X × Y) ≃ₕ X :=
  (HomotopyEquiv.prodContractibleAt X (id_nullhomotopic Y).choose).symm

/-- The underlying map of the homotopy equivalence `X × Y ≃ₕ X` for contractible `Y` is the
projection. -/
theorem HomotopyEquiv.prodContractible_toFun [ContractibleSpace Y] :
    (HomotopyEquiv.prodContractible X Y).toFun = fst :=
  (rfl)

/-- The homotopy equivalence `X × Y ≃ₕ X` for contractible `Y` is the projection. -/
@[simp]
theorem HomotopyEquiv.coe_prodContractible [ContractibleSpace Y] :
    ⇑(HomotopyEquiv.prodContractible X Y) = Prod.fst :=
  (rfl)

/-- **A cylinder deforms onto each of its slices.** For a point `t` of the interval `[a, b]`, the
slice `x ↦ (x, t)` is a homotopy equivalence `X ≃ₕ X × [a, b]`, with homotopy inverse the
projection: at time `s` a point `(x, u)` is sent to `(x, t + s (u - t))`. -/
def HomotopyEquiv.prodIcc {a b : ℝ} (t : Set.Icc a b) :
    X ≃ₕ X × Set.Icc a b where
  toFun := ⟨fun x ↦ (x, t), by fun_prop⟩
  invFun := .fst
  left_inv := ⟨.refl _⟩
  right_inv := ⟨
    { toFun p := (p.2.1, ⟨t + p.1 * (p.2.2 - t), by
        obtain ⟨⟨s, hs₀, hs₁⟩, -, u, hu₀, hu₁⟩ := p
        obtain ⟨t, ht₀, ht₁⟩ := t
        constructor <;> nlinarith⟩)
      continuous_toFun := by fun_prop
      map_zero_left p := by simp
      map_one_left p := by simp }⟩

/-- The slice homotopy equivalence at `t` sends `x` to `(x, t)`. -/
@[simp]
theorem HomotopyEquiv.prodIcc_apply {a b : ℝ} (t : Set.Icc a b) (x : X) :
    HomotopyEquiv.prodIcc t x = (x, t) :=
  (rfl)

/-- The homotopy inverse of a slice homotopy equivalence is the projection. -/
@[simp]
theorem HomotopyEquiv.prodIcc_symm_apply {a b : ℝ} (t : Set.Icc a b)
    (p : X × Set.Icc a b) : (HomotopyEquiv.prodIcc t).symm p = p.1 :=
  (rfl)

section ZeroSection

variable (X) (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- **The zero section of a product with a real vector space is a homotopy equivalence.** The
zero section `x ↦ (x, 0)` is a homotopy equivalence `X ≃ₕ X × E`, with homotopy inverse the
projection: at time `t` a point `(x, v)` is sent to `(x, t • v)`. -/
def HomotopyEquiv.prodZeroSection : X ≃ₕ X × E where
  toFun := ⟨fun x ↦ (x, 0), by fun_prop⟩
  invFun := .fst
  left_inv := ⟨.refl _⟩
  right_inv := ⟨
    { toFun p := (p.2.1, (p.1 : ℝ) • p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left p := by simp
      map_one_left p := by simp }⟩

/-- The zero section homotopy equivalence sends `x` to `(x, 0)`. -/
@[simp]
theorem HomotopyEquiv.prodZeroSection_apply (x : X) :
    HomotopyEquiv.prodZeroSection X E x = (x, 0) :=
  (rfl)

/-- The homotopy inverse of the zero section homotopy equivalence is the projection. -/
@[simp]
theorem HomotopyEquiv.prodZeroSection_symm_apply (p : X × E) :
    (HomotopyEquiv.prodZeroSection X E).symm p = p.1 :=
  (rfl)

end ZeroSection

/-- **Left and right homotopy inverses are homotopic.** If `l ∘ f ≃ id` and `f ∘ r ≃ id`, then
`l ≃ l f r ≃ r`. In particular `f` is then a homotopy equivalence, with `l` and `r` both two-sided
homotopy inverses. -/
theorem Homotopic.homotopic_of_comp_homotopic_id {f : C(X, Y)}
    {l r : C(Y, X)} (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : l.Homotopic r := by
  have h₁ := (Homotopic.refl l).comp hr.symm
  have h₂ := hl.comp (Homotopic.refl r)
  simp only [comp_id, id_comp, comp_assoc] at h₁ h₂
  exact h₁.trans h₂

/-- **A left homotopy inverse with its own left homotopy inverse is a right homotopy inverse.** If
`l ∘ f ≃ id` and `k ∘ l ≃ id`, then `k ≃ f` as left and right homotopy inverses of `l`, so
`f ∘ l ≃ k ∘ l ≃ id`. -/
theorem Homotopic.comp_homotopic_id_of_comp_homotopic_id {f : C(X, Y)}
    {l : C(Y, X)} {k : C(X, Y)} (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hk : (k.comp l).Homotopic (ContinuousMap.id Y)) :
    (f.comp l).Homotopic (ContinuousMap.id Y) :=
  ((hk.homotopic_of_comp_homotopic_id hl).symm.comp (.refl l)).trans hk

/-- **Homotopy retracts compose.** If `r ∘ i ≃ id_X` for maps `X → Y → X` and `r' ∘ i' ≃ id_Y` for
maps `Y → Z → Y`, then `(r ∘ r') ∘ (i' ∘ i) ≃ id_X`. -/
theorem Homotopic.comp_comp_comp_homotopic_id {i : C(X, Y)} {r : C(Y, X)} {i' : C(Y, Z)}
    {r' : C(Z, Y)} (h : (r.comp i).Homotopic (ContinuousMap.id X))
    (h' : (r'.comp i').Homotopic (ContinuousMap.id Y)) :
    ((r.comp r').comp (i'.comp i)).Homotopic (ContinuousMap.id X) := by
  have h₁ := ((Homotopic.refl r).comp h').comp (.refl i)
  simp only [comp_id, comp_assoc] at h₁ ⊢
  exact h₁.trans h

/-- **A one-sided homotopy inverse of a homotopy equivalence is two-sided.** For `e : X ≃ₕ Y` and
`g : C(Y, X)`, `g ∘ e ≃ id` if and only if `e ∘ g ≃ id`. A left homotopy inverse `g` is homotopic
to the right homotopy inverse `e⁻¹`, so `e ∘ g ≃ e ∘ e⁻¹ ≃ id`. Conversely, a right homotopy
inverse `g` is a left one by `ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id`,
since `e` has the left homotopy inverse `e⁻¹`. -/
theorem HomotopyEquiv.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id
    (e : X ≃ₕ Y) {g : C(Y, X)} :
    (g.comp e.toFun).Homotopic (ContinuousMap.id X) ↔
      (e.toFun.comp g).Homotopic (ContinuousMap.id Y) :=
  ⟨fun hg ↦ ((Homotopic.refl e.toFun).comp
      (hg.homotopic_of_comp_homotopic_id e.right_inv)).trans e.right_inv,
    fun hg ↦ hg.comp_homotopic_id_of_comp_homotopic_id e.left_inv⟩

/-- **Composing with a homotopy equivalence preserves and reflects homotopy**: for `e : X ≃ₕ Y`, two
maps `g` and `g'` into `X` are homotopic if and only if `e ∘ g` and `e ∘ g'` are. -/
theorem HomotopyEquiv.comp_homotopic_comp_iff (e : X ≃ₕ Y) {g g' : C(Z, X)} :
    (e.toFun.comp g).Homotopic (e.toFun.comp g') ↔ g.Homotopic g' := by
  refine ⟨fun h ↦ ?_, (Homotopic.refl _).comp⟩
  have key (g : C(Z, X)) : (e.invFun.comp (e.toFun.comp g)).Homotopic g := by
    simpa only [comp_assoc, id_comp] using e.left_inv.comp (.refl g)
  exact (key g).symm.trans (((Homotopic.refl _).comp h).trans (key g'))

/-- **A map homotopic to a homotopy equivalence is a homotopy equivalence**, with the same
homotopy inverse: `e.ofHomotopic f hf` has forward map `f`. -/
def HomotopyEquiv.ofHomotopic (e : X ≃ₕ Y) (f : C(X, Y)) (hf : f.Homotopic e.toFun) :
    X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((Homotopic.refl e.invFun).comp hf).trans e.left_inv
  right_inv := (hf.comp (Homotopic.refl e.invFun)).trans e.right_inv

theorem HomotopyEquiv.ofHomotopic_toFun (e : X ≃ₕ Y) (f : C(X, Y)) (hf : f.Homotopic e.toFun) :
    (e.ofHomotopic f hf).toFun = f :=
  (rfl)

theorem HomotopyEquiv.ofHomotopic_invFun (e : X ≃ₕ Y) (f : C(X, Y)) (hf : f.Homotopic e.toFun) :
    (e.ofHomotopic f hf).invFun = e.invFun :=
  (rfl)

/-- The homotopy equivalence `e.ofHomotopic f hf` is the map `f`. -/
@[simp]
theorem HomotopyEquiv.coe_ofHomotopic (e : X ≃ₕ Y) (f : C(X, Y)) (hf : f.Homotopic e.toFun) :
    ⇑(e.ofHomotopic f hf) = f :=
  (rfl)

/-- The inverse of `e.ofHomotopic f hf` is the inverse of `e`. -/
@[simp]
theorem HomotopyEquiv.coe_ofHomotopic_symm (e : X ≃ₕ Y) (f : C(X, Y))
    (hf : f.Homotopic e.toFun) : ⇑(e.ofHomotopic f hf).symm = e.symm :=
  (rfl)

end ContinuousMap
