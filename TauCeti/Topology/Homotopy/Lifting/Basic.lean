/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Homotopy.OfApplyZero

/-!
# The homotopy lifting property

A map `p : E → B` has the *homotopy lifting property* with respect to a space `A` when every
homotopy `H : I × A → B` whose initial map lifts along `p` to `f : A → E` lifts along `p` to a
homotopy `G : I × A → E` starting at `f`.  The property is stated for maps between topological
spaces in arbitrary universes.  Covering maps have it for every space
(`IsCoveringMap.hasHomotopyLiftingProperty`), as do product projections
(`TauCeti.hasHomotopyLiftingProperty_fst`), maps to a subsingleton
(`TauCeti.hasHomotopyLiftingProperty_of_subsingleton`) and homeomorphisms
(`Homeomorph.hasHomotopyLiftingProperty`); it is closed under composition
(`TauCeti.HasHomotopyLiftingProperty.comp`), products
(`TauCeti.HasHomotopyLiftingProperty.prodMap`), base change
(`TauCeti.HasHomotopyLiftingProperty.pullback`), restriction over a subset of the base
(`TauCeti.HasHomotopyLiftingProperty.restrictPreimage`) and restriction to a subset of the total
space closed under joining by paths (`TauCeti.HasHomotopyLiftingProperty.comp_subtypeVal`), and
passes to postcomposition on mapping spaces out of a locally compact space `K` from the test space
`A × K` (`TauCeti.HasHomotopyLiftingProperty.postcomp`); homotopy lifting of
`U.restrictPreimage p` lifts homotopies valued in `U`
(`TauCeti.HasHomotopyLiftingProperty.exists_lift_of_mem`); it depends on the space only up to
homeomorphism (`Homeomorph.hasHomotopyLiftingProperty_iff`), passes from open subsets along open
embeddings (`TauCeti.HasHomotopyLiftingProperty.of_isOpenEmbedding`). A lift of the initial map of a
homotopy gives a homotopic lift of its terminal map
(`TauCeti.HasHomotopyLiftingProperty.exists_homotopic_lift` and its bundled form
`TauCeti.HasHomotopyLiftingProperty.exists_homotopic_comp_eq`), so homotopic maps admit lifts
simultaneously (`TauCeti.HasHomotopyLiftingProperty.exists_lift_iff_of_homotopic`). A map with the
homotopy lifting property also lifts paths
(`TauCeti.HasHomotopyLiftingProperty.exists_path_lift`), from fibre to fibre
(`TauCeti.HasHomotopyLiftingProperty.exists_path_lift_fiber`), so that a point of the total space
over the path component of `b` is joined to the fibre over `b`
(`TauCeti.HasHomotopyLiftingProperty.exists_joined_of_joined`). Over a base contracted onto a
point, it has a section through the path component of every point of the fibre over that point
(`TauCeti.HasHomotopyLiftingProperty.exists_section`). By uniqueness of lifts, a covering
map also lifts a free homotopy of loops to a free homotopy of loops starting at any loop lifting the
first loop (`IsCoveringMap.exists_lift_freeHomotopy`). A local inverse chart through a point
of a lifted path recovers the lift near that parameter.

Serre fibrations, the maps with the homotopy lifting property with respect to every disk, are in
`TauCeti.Topology.Homotopy.SerreFibration.Basic`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2, the homotopy lifting property.
-/

public section

open unitInterval

universe u v w w'

section HomotopyLifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {A : Type w} [TopologicalSpace A] {A' : Type w'} [TopologicalSpace A'] {p : E → B}

namespace TauCeti

/-- A map `p : E → B` has the *homotopy lifting property* with respect to a space `A` when every
homotopy `H : I × A → B` whose initial map lifts along `p` to some `f : A → E` lifts along `p` to a
homotopy `G : I × A → E` starting at `f`. -/
@[expose] def HasHomotopyLiftingProperty (p : E → B) (A : Type w) [TopologicalSpace A] : Prop :=
  ∀ (f : C(A, E)) (H : C(I × A, B)), (∀ a, H (0, a) = p (f a)) →
    ∃ G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a

/-- If `p` has the homotopy lifting property with respect to `A`, a continuous lift of the initial
map of a homotopy gives a continuous lift of the terminal map that is homotopic to the initial
lift. -/
theorem HasHomotopyLiftingProperty.exists_homotopic_lift (hp : HasHomotopyLiftingProperty p A)
    {f g : C(A, B)} (hfg : f.Homotopic g) (u : C(A, E)) (hu : p ∘ u = f) :
    ∃ v : C(A, E), p ∘ v = g ∧ u.Homotopic v := by
  obtain ⟨H⟩ := hfg
  obtain ⟨G, hG, hG₀⟩ := hp u H.toContinuousMap fun a ↦
    (H.apply_zero a).trans (congrFun hu a).symm
  refine ⟨G.curry 1, ?_, ⟨ContinuousMap.Homotopy.ofApplyZero G hG₀⟩⟩
  funext a
  rw [Function.comp_apply, ContinuousMap.curry_apply]
  exact (congrFun hG (1, a)).trans (H.apply_one a)

/-- If `p` has the homotopy lifting property with respect to `A`, homotopic maps from `A` admit
continuous lifts along `p` simultaneously. -/
theorem HasHomotopyLiftingProperty.exists_lift_iff_of_homotopic
    (hp : HasHomotopyLiftingProperty p A) {f g : C(A, B)} (hfg : f.Homotopic g) :
    (∃ u : C(A, E), p ∘ u = f) ↔ ∃ v : C(A, E), p ∘ v = g := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hp.exists_homotopic_lift hfg u hu).imp fun _ hv ↦ hv.1
  · rintro ⟨v, hv⟩
    exact (hp.exists_homotopic_lift hfg.symm v hv).imp fun _ hu ↦ hu.1

/-- The bundled form of `HasHomotopyLiftingProperty.exists_homotopic_lift`: if `p ∘ f` is homotopic
to `g`, then `g = p ∘ f'` for some `f'` homotopic to `f`. -/
theorem HasHomotopyLiftingProperty.exists_homotopic_comp_eq {p : C(E, B)}
    (h : HasHomotopyLiftingProperty p A) (f : C(A, E)) {g : C(A, B)}
    (hfg : (p.comp f).Homotopic g) : ∃ f' : C(A, E), f.Homotopic f' ∧ p.comp f' = g := by
  obtain ⟨f', hf', hff'⟩ := h.exists_homotopic_lift hfg f (ContinuousMap.coe_comp p f).symm
  exact ⟨f', hff', ContinuousMap.coe_injective ((ContinuousMap.coe_comp p f').trans hf')⟩

/-- A map with the homotopy lifting property with respect to a nonempty space lifts paths: a path
in `B` starting at `p e` lifts to a path in `E` starting at `e`. -/
theorem HasHomotopyLiftingProperty.exists_path_lift [Nonempty A]
    (h : HasHomotopyLiftingProperty p A) {e : E} {b : B} (γ : Path (p e) b) :
    ∃ Γ : C(I, E), Γ 0 = e ∧ p ∘ Γ = γ := by
  obtain ⟨G, hG, hG₀⟩ := h (.const A e) ⟨fun x ↦ γ x.1, by fun_prop⟩ fun _ ↦ γ.source
  let a : A := Classical.arbitrary A
  refine ⟨⟨fun t ↦ G (t, a), by fun_prop⟩, hG₀ a, funext fun t ↦ ?_⟩
  exact congrFun hG (t, a)

/-- A map with the homotopy lifting property with respect to a nonempty space lifts a path `γ`
from `b₀` to `b₁`, from each point `x` of the fibre over `b₀`, to a path of `E` from `x` ending in
the fibre over `b₁`. -/
theorem HasHomotopyLiftingProperty.exists_path_lift_fiber [Nonempty A]
    (h : HasHomotopyLiftingProperty p A) {b₀ b₁ : B} (γ : Path b₀ b₁) (x : p ⁻¹' {b₀}) :
    ∃ (y : p ⁻¹' {b₁}) (Γ : Path (x : E) y), ∀ t, p (Γ t) = γ t := by
  obtain ⟨Γ, hΓ₀, hΓ⟩ := h.exists_path_lift (γ.cast x.property rfl)
  have hΓ' (t : I) : p (Γ t) = γ t := congrFun hΓ t
  exact ⟨⟨Γ 1, (hΓ' 1).trans γ.target⟩, ⟨Γ, hΓ₀, rfl⟩, hΓ'⟩

/-- For a map with the homotopy lifting property with respect to a nonempty space, a point `y` of
the total space whose image is joined to `b` is joined to a point of the fibre over `b`. -/
theorem HasHomotopyLiftingProperty.exists_joined_of_joined [Nonempty A]
    (h : HasHomotopyLiftingProperty p A) {b : B} {y : E} (hy : Joined (p y) b) :
    ∃ x : p ⁻¹' {b}, Joined (x : E) y := by
  obtain ⟨x, Γ, -⟩ := h.exists_path_lift_fiber hy.somePath ⟨y, rfl⟩
  exact ⟨x, ⟨Γ.symm⟩⟩

/-- For a map with the homotopy lifting property with respect to a nonempty space onto a
path-connected space, every point of the total space is joined to a point of the fibre over `b`. -/
theorem HasHomotopyLiftingProperty.exists_joined [Nonempty A] [PathConnectedSpace B]
    (h : HasHomotopyLiftingProperty p A) (b : B) (y : E) : ∃ x : p ⁻¹' {b}, Joined (x : E) y :=
  h.exists_joined_of_joined (PathConnectedSpace.joined _ _)

/-- **Sections over a base contracted onto a point.** Let `p : E → B` have the homotopy lifting
property with respect to `B` itself, and let `H` be a homotopy from the constant map at `b` to the
identity of `B` that keeps `b` fixed. Then every point `e` over `b` is joined, inside the fibre over
`b`, to the value at `b` of a continuous section `s` of `p`: lift `H` starting at the constant map
at `e`, and take its end. -/
theorem HasHomotopyLiftingProperty.exists_section (h : HasHomotopyLiftingProperty p B) {b : B}
    (H : (ContinuousMap.const B b).Homotopy (ContinuousMap.id B)) (hb : ∀ t, H (t, b) = b)
    {e : E} (he : p e = b) :
    ∃ s : C(B, E), p ∘ s = id ∧ JoinedIn (p ⁻¹' {b}) e (s b) := by
  obtain ⟨G, hG, hG₀⟩ := h (.const B e) H.toContinuousMap fun a ↦ (H.apply_zero a).trans he.symm
  have hpG (t : I) (x : B) : p (G (t, x)) = H (t, x) := congrFun hG (t, x)
  refine ⟨⟨fun x ↦ G (1, x), by fun_prop⟩, funext fun x ↦ (hpG 1 x).trans (H.apply_one x),
    ⟨⟨fun t ↦ G (t, b), by fun_prop⟩, hG₀ b, rfl⟩, fun t ↦ ?_⟩
  exact (hpG t b).trans (hb t)

/-- A map with the homotopy lifting property with respect to a nonempty space, from a nonempty
space onto a path-connected space, is surjective. -/
theorem HasHomotopyLiftingProperty.surjective [Nonempty A] [Nonempty E] [PathConnectedSpace B]
    (h : HasHomotopyLiftingProperty p A) : Function.Surjective p := by
  intro b
  obtain ⟨x, -⟩ := h.exists_joined b (Classical.arbitrary E)
  exact ⟨x, x.property⟩

/-- The projection `B × F → B` has the homotopy lifting property with respect to every space: a
homotopy lifts by keeping the `F`-coordinate of the initial lift fixed. -/
theorem hasHomotopyLiftingProperty_fst (F : Type*) [TopologicalSpace F] (A : Type w)
    [TopologicalSpace A] : HasHomotopyLiftingProperty (Prod.fst : B × F → B) A :=
  fun f H hH ↦ ⟨⟨fun x ↦ (H x, (f x.2).2), by fun_prop⟩, rfl, fun a ↦ Prod.ext (hH a) rfl⟩

/-- A map to a subsingleton space has the homotopy lifting property with respect to every space:
a homotopy lifts as the constant homotopy of the initial lift. -/
theorem hasHomotopyLiftingProperty_of_subsingleton [Subsingleton B] (A : Type w)
    [TopologicalSpace A] : HasHomotopyLiftingProperty p A :=
  fun f _ _ ↦ ⟨f.comp ContinuousMap.snd, funext fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩

/-- The product of two maps with the homotopy lifting property with respect to `A` has it as well:
a homotopy lifts coordinatewise. -/
theorem HasHomotopyLiftingProperty.prodMap {E' : Type*} {B' : Type*} [TopologicalSpace E']
    [TopologicalSpace B'] {q : E' → B'} (hp : HasHomotopyLiftingProperty p A)
    (hq : HasHomotopyLiftingProperty q A) : HasHomotopyLiftingProperty (Prod.map p q) A := by
  intro f H hH
  obtain ⟨G₁, hG₁, hG₁₀⟩ := hp (ContinuousMap.fst.comp f) (ContinuousMap.fst.comp H)
    fun a ↦ congrArg Prod.fst (hH a)
  obtain ⟨G₂, hG₂, hG₂₀⟩ := hq (ContinuousMap.snd.comp f) (ContinuousMap.snd.comp H)
    fun a ↦ congrArg Prod.snd (hH a)
  exact ⟨G₁.prodMk G₂, funext fun x ↦ Prod.ext (congrFun hG₁ x) (congrFun hG₂ x),
    fun a ↦ Prod.ext (hG₁₀ a) (hG₂₀ a)⟩

/-- A homeomorphism has the homotopy lifting property with respect to every space. -/
theorem _root_.Homeomorph.hasHomotopyLiftingProperty (e : E ≃ₜ B) (A : Type w)
    [TopologicalSpace A] : HasHomotopyLiftingProperty e A :=
  fun f H hH ↦ ⟨e.symm.toContinuousMap.comp H, funext fun x ↦ by simp, fun a ↦ by simp [hH a]⟩

/-- The homotopy lifting property is closed under composition. -/
theorem HasHomotopyLiftingProperty.comp {C : Type*} [TopologicalSpace C] {q : B → C}
    (hq : HasHomotopyLiftingProperty q A) (hp : HasHomotopyLiftingProperty p A)
    (hpc : Continuous p) : HasHomotopyLiftingProperty (q ∘ p) A := by
  intro f H hH
  obtain ⟨G₁, hG₁, hG₁₀⟩ := hq ((ContinuousMap.mk p hpc).comp f) H hH
  obtain ⟨G₂, hG₂, hG₂₀⟩ := hp f G₁ hG₁₀
  exact ⟨G₂, by rw [Function.comp_assoc, hG₂, hG₁], hG₂₀⟩

/-- The homotopy lifting property passes to the base change `{(b', e) | g b' = p e} → B'` along
any continuous map `g : B' → B`. -/
theorem HasHomotopyLiftingProperty.pullback {B' : Type*} [TopologicalSpace B']
    (hp : HasHomotopyLiftingProperty p A) (g : C(B', B)) :
    HasHomotopyLiftingProperty (fun x : {x : B' × E // g x.1 = p x.2} ↦ x.val.1) A := by
  intro f H hH
  let f' : C(A, E) := ⟨fun a ↦ (f a).val.2, by fun_prop⟩
  obtain ⟨G, hG, hG₀⟩ := hp f' (g.comp H) fun a ↦ by
    simp only [ContinuousMap.comp_apply, hH a, f', ContinuousMap.coe_mk]
    exact (f a).property
  refine ⟨⟨fun x ↦ ⟨(H x, G x), (congrFun hG x).symm⟩, by fun_prop⟩, funext fun x ↦ rfl, fun a ↦ ?_⟩
  exact Subtype.ext (Prod.ext (hH a) (hG₀ a))

/-- The homotopy lifting property passes to the restriction `p⁻¹(t) → t` of `p` over any subset
`t` of the base: a lift of a homotopy in `t` lies over `t`. -/
theorem HasHomotopyLiftingProperty.restrictPreimage (hp : HasHomotopyLiftingProperty p A)
    (t : Set B) : HasHomotopyLiftingProperty (t.restrictPreimage p) A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ := hp ((⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' t, E)).comp f)
    ((⟨Subtype.val, continuous_subtypeVal⟩ : C(t, B)).comp H) fun a ↦ congrArg Subtype.val (hH a)
  have hGt (x : I × A) : p (G x) ∈ t := by
    have hx := congrFun hG x
    simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hx
    rw [hx]
    exact (H x).property
  exact ⟨⟨fun x ↦ ⟨G x, hGt x⟩, by fun_prop⟩, funext fun x ↦ Subtype.ext (congrFun hG x),
    fun a ↦ Subtype.ext (hG₀ a)⟩

/-- The homotopy lifting property passes to the restriction `S → B` of `p` to a subset `S` of the
total space that is closed under joining by paths, for instance a union of path components: each
value of a lift is joined to the starting point of its track. -/
theorem HasHomotopyLiftingProperty.comp_subtypeVal (hp : HasHomotopyLiftingProperty p A)
    {S : Set E} (hS : ∀ ⦃e e' : E⦄, e ∈ S → Joined e e' → e' ∈ S) :
    HasHomotopyLiftingProperty (p ∘ Subtype.val : S → B) A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ :=
    hp ((⟨Subtype.val, continuous_subtypeVal⟩ : C(S, E)).comp f) H hH
  have hGS (x : I × A) : G x ∈ S := by
    have : PathConnectedSpace I :=
      (Set.projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).pathConnectedSpace continuous_projIcc
    have h : Joined ((0 : I), x.2) x := (PathConnectedSpace.joined _ _).prod (Joined.refl x.2)
    have h' := h.map G.continuous
    rw [hG₀] at h'
    exact hS (f x.2).property h'
  exact ⟨⟨fun x ↦ ⟨G x, hGS x⟩, by fun_prop⟩, hG, fun a ↦ Subtype.ext (hG₀ a)⟩

/-- The homotopy lifting property passes to the corestriction `E → S` of `p` to a subset `S` of the
base containing its range: a lift along `p` of a homotopy valued in `S` is a lift along the
corestriction. -/
theorem HasHomotopyLiftingProperty.codRestrict (hp : HasHomotopyLiftingProperty p A) {S : Set B}
    (hS : ∀ e, p e ∈ S) : HasHomotopyLiftingProperty (Set.codRestrict p S hS) A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ := hp f ((⟨Subtype.val, continuous_subtypeVal⟩ : C(S, B)).comp H)
    fun a ↦ congrArg Subtype.val (hH a)
  exact ⟨G, funext fun x ↦ Subtype.ext (congrFun hG x), hG₀⟩

/-- If the restriction `U.restrictPreimage p : p ⁻¹' U → U` over `U : Set B` has the homotopy
lifting property with respect to `A`, then every homotopy `H : C(I × A, B)` valued in `U` whose
initial map lifts along `p` to `f : C(A, E)` lifts along `p` to a homotopy `G : C(I × A, E)`
starting at `f`. -/
theorem HasHomotopyLiftingProperty.exists_lift_of_mem {U : Set B}
    (h : HasHomotopyLiftingProperty (U.restrictPreimage p) A)
    (f : C(A, E)) (H : C(I × A, B)) (hHU : ∀ z, H z ∈ U) (hH : ∀ a, H (0, a) = p (f a)) :
    ∃ G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a := by
  have hfU (a : A) : f a ∈ p ⁻¹' U := by
    rw [Set.mem_preimage, ← hH a]
    exact hHU (0, a)
  obtain ⟨G, hG, hG₀⟩ := h ⟨fun a ↦ ⟨f a, hfU a⟩, by fun_prop⟩
    ⟨fun z ↦ ⟨H z, hHU z⟩, by fun_prop⟩ fun a ↦ Subtype.ext (hH a)
  exact ⟨(ContinuousMap.subtypeVal _).comp G,
    funext fun z ↦ congrArg Subtype.val (congrFun hG z),
    fun a ↦ congrArg Subtype.val (hG₀ a)⟩

/-- The homotopy lifting property passes to retracts of the test space. -/
theorem HasHomotopyLiftingProperty.of_retract (hp : HasHomotopyLiftingProperty p A')
    (i : C(A, A')) (r : C(A', A)) (hr : Function.LeftInverse r i) :
    HasHomotopyLiftingProperty p A := by
  intro f H h
  obtain ⟨G, hG, hG₀⟩ := hp (f.comp r)
    ⟨fun z ↦ H (z.1, r z.2), by fun_prop⟩ (fun y ↦ h (r y))
  refine ⟨⟨fun z ↦ G (z.1, i z.2), by fun_prop⟩, ?_, ?_⟩
  · funext z
    simpa [hr z.2] using congrFun hG (z.1, i z.2)
  · intro x
    simpa [hr x] using hG₀ (i x)

/-- The homotopy lifting property with respect to a space passes to every space homeomorphic to
it. -/
theorem HasHomotopyLiftingProperty.of_homeomorph (h : HasHomotopyLiftingProperty p A')
    (e : A ≃ₜ A') : HasHomotopyLiftingProperty p A :=
  h.of_retract e.toContinuousMap e.symm.toContinuousMap e.symm_apply_apply

/-- If `p` has the homotopy lifting property with respect to every open subset of `A'`, then it has
the homotopy lifting property with respect to every space admitting an open embedding into `A'`. -/
theorem HasHomotopyLiftingProperty.of_isOpenEmbedding
    (h : ∀ W : Set A', IsOpen W → HasHomotopyLiftingProperty p W)
    {e : A → A'} (he : Topology.IsOpenEmbedding e) :
    HasHomotopyLiftingProperty p A :=
  (h (Set.range e) he.isOpen_range).of_homeomorph he.toHomeomorph

/-- **The homotopy lifting property for mapping spaces.** If `q` has the homotopy lifting property
with respect to `A × K` and `K` is locally compact, then postcomposition with `q`, from `C(K, E)` to
`C(K, B)`, has the homotopy lifting property with respect to `A`. -/
theorem HasHomotopyLiftingProperty.postcomp {K : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    {q : C(E, B)} (h : HasHomotopyLiftingProperty q (A × K)) :
    HasHomotopyLiftingProperty (q.comp : C(K, E) → C(K, B)) A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ := h f.uncurry
    (H.uncurry.comp ⟨fun x : I × A × K ↦ ((x.1, x.2.1), x.2.2), by fun_prop⟩)
    fun a ↦ DFunLike.congr_fun (hH a.1) a.2
  refine ⟨(G.comp ⟨fun x : (I × A) × K ↦ (x.1.1, x.1.2, x.2), by fun_prop⟩).curry,
    funext fun x ↦ ContinuousMap.ext fun k ↦ congrFun hG (x.1, x.2, k),
    fun a ↦ ContinuousMap.ext fun k ↦ hG₀ (a, k)⟩

end TauCeti

open TauCeti

/-- The homotopy lifting property with respect to a space depends on the space only up to
homeomorphism. -/
theorem Homeomorph.hasHomotopyLiftingProperty_iff (e : A ≃ₜ A') :
    HasHomotopyLiftingProperty p A ↔ HasHomotopyLiftingProperty p A' :=
  ⟨fun h ↦ h.of_homeomorph e.symm, fun h ↦ h.of_homeomorph e⟩

/-- A covering map has the homotopy lifting property with respect to every space. -/
theorem IsCoveringMap.hasHomotopyLiftingProperty (hp : IsCoveringMap p) (A : Type w)
    [TopologicalSpace A] : HasHomotopyLiftingProperty p A :=
  fun f H hH ↦ ⟨hp.liftHomotopy H f hH, hp.liftHomotopy_lifts H f hH, hp.liftHomotopy_zero H f hH⟩

/-- **Lifting free homotopies of loops through a covering map.** Let `H : I × I → B` be a free
homotopy of loops, so that each `H (·, s)` is a loop, and let `γ` be a loop in `E` lifting the
first loop `H (·, 0)`. Then `H` lifts to a free homotopy of loops `G` starting at `γ`:
`p ∘ G = H`, `G (·, 0) = γ`, and each `G (·, s)` is a loop. -/
theorem IsCoveringMap.exists_lift_freeHomotopy (hp : IsCoveringMap p) (H : C(I × I, B))
    (hH : ∀ s, H (0, s) = H (1, s)) (γ : C(I, E)) (hγ : ∀ t, p (γ t) = H (t, 0))
    (hγ₁ : γ 0 = γ 1) :
    ∃ G : C(I × I, E), p ∘ G = H ∧ (∀ t, G (t, 0) = γ t) ∧ ∀ s, G (0, s) = G (1, s) := by
  -- Lift the path `s ↦ H (0, s)` of base points from `γ 0`, then the whole homotopy.
  let c : C(I, B) := H.comp ((ContinuousMap.const I 0).prodMk (ContinuousMap.id I))
  let c' := hp.liftPath c (γ 0) (hγ 0).symm
  have hc' : ∀ s, H (0, s) = p (c' s) := fun s ↦
    (congr_fun (hp.liftPath_lifts c _ (hγ 0).symm) s).symm
  let G := hp.liftHomotopy H c' hc'
  have hG : ∀ t s, p (G (t, s)) = H (t, s) := fun t s ↦
    congr_fun (hp.liftHomotopy_lifts H c' hc') (t, s)
  -- By uniqueness of lifts, the bottom edge of `G` is `γ`, and each `G (·, s)` is a loop.
  have hbot : ∀ t, G (t, 0) = γ t := congr_fun <| hp.eq_of_comp_eq (g₁ := fun t ↦ G (t, 0))
    (G.continuous.comp (Continuous.prodMk_left 0)) γ.continuous
    (funext fun t ↦ (hG t 0).trans (hγ t).symm) 0
    ((hp.liftHomotopy_zero H c' hc' 0).trans (hp.liftPath_zero c _ (hγ 0).symm))
  refine ⟨G, funext fun ts ↦ hG ts.1 ts.2, hbot, congr_fun <| hp.eq_of_comp_eq
    (g₁ := fun s ↦ G (0, s)) (G.continuous.comp (Continuous.prodMk_right 0))
    (G.continuous.comp (Continuous.prodMk_right 1))
    (funext fun s ↦ (hG 0 s).trans ((hH s).trans (hG 1 s).symm)) 0 ?_⟩
  rw [hbot, hbot, hγ₁]


namespace IsCoveringMap

open Filter Function Topology unitInterval

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsCoveringMap p)

/-- Projecting the lifted path at a parameter recovers the original path there. -/
theorem apply_liftPath (γ : C(I, B)) (e : E) (h : γ 0 = p e) (t : I) :
    p (hp.liftPath γ e h t) = γ t :=
  congrFun (hp.liftPath_lifts γ e h) t

/-- An equality with a projected lift tests the value of the original path. -/
@[simp]
theorem apply_liftPath_eq_iff (γ : C(I, B)) (e : E) (h : γ 0 = p e) (t : I) (y : B) :
    p (hp.liftPath γ e h t) = y ↔ γ t = y :=
  Iff.of_eq (congrArg (· = y) (hp.apply_liftPath γ e h t))

/-- Near a path parameter, the inverse chart through the lifted point recovers the lifted path. -/
theorem localInverseAt_comp_path_eventuallyEq_liftPath
    (γ : C(I, B)) (e : E) (h : γ 0 = p e) (t : I) :
    (hp.isLocalHomeomorph.localInverseAt (hp.liftPath γ e h t)) ∘ γ =ᶠ[𝓝 t]
      hp.liftPath γ e h := by
  have hinv := hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
    (e := hp.liftPath γ e h t) continuousAt_id
    hp.isLocalHomeomorph.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
  have hpath := hinv.comp_tendsto (hp.liftPath γ e h).continuous.continuousAt
  filter_upwards [hpath] with u hu
  simp only [Function.comp_apply, id_eq] at hu ⊢
  rwa [← hp.apply_liftPath γ e h u]

end IsCoveringMap
