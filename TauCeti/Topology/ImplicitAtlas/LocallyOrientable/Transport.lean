/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
import TauCeti.RepresentationTheory.SignDet

/-!
# Transport of orientation lines between the lifts of a point of a footprint

Let `𝒜` be an implicit atlas of virtual dimension `d`. A point `y` of the regular footprint
`V_I ⊆ X` is the image `ψ_∅I(x)` of regular zeros `x ∈ X_I^reg ∩ s_I⁻¹(0)`, and any two of these
lifts differ by an element of the isotropy group `Γ_I`, the fibres of `ψ_∅I` being the orbits of
`Γ_I` (`TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`). The virtual orientation sheaf
`o_X` is to have at `y` the line `o_x ⊗ o(E_I)^∨`, where `o_x = Hₙ(X_I, X_I ∖ {x}; ℤ)`,
`n = d + dim E_I`, is the local orientation line of the regular locus at a lift `x` (Pardon,
Definition 4.1.3). For this line not to depend on the lift, the lines at two lifts must be
identified canonically. This file constructs that identification.

An element `g ∈ Γ_I` with `g x = x'` acts on `o_x ⊗ o(E_I)^∨` by the map it induces on local
homology, tensored with its action on the dual orientation line of `E_I`, which is multiplication
by the sign of `det ρ_I(g)`. As in `TauCeti.ImplicitAtlas.IsLocallyOrientable`, the second factor
is recorded by that sign, so the *orientation transport* along `g` is

`sign (det ρ_I(g)) • g_* : Hₖ(X_I, X_I ∖ {x}) ⟶ Hₖ(X_I, X_I ∖ {x'})`

(`TauCeti.ImplicitAtlas.orientationTransport`). It is the identity for `g = 1`
(`TauCeti.ImplicitAtlas.orientationTransport_one`), multiplicative
(`TauCeti.ImplicitAtlas.orientationTransport_comp`), and so an isomorphism
(`TauCeti.ImplicitAtlas.orientationTransportIso`).

* **Local orientability.** An atlas is locally orientable exactly when, at every regular zero `x`
  and in the degree `n = d + dim E_I`, the transport along every element of the stabilizer of `x`
  is the identity (`TauCeti.ImplicitAtlas.isLocallyOrientable_iff_orientationTransport_eq_id`).
* **Independence of the group element.** Hence, in a locally orientable atlas, the transport from
  a regular zero `x` to `x'` does not depend on the element `g` with `g x = x'` along which it is
  taken (`TauCeti.ImplicitAtlas.IsLocallyOrientable.orientationTransport_eq`): two such elements
  differ by an element of the stabilizer of `x`.
* **Transport between lifts.** For two lifts `x`, `x'` of the same point of `V_I`, the *lift
  transport* (`TauCeti.ImplicitAtlas.liftTransport`) is the orientation transport along some
  `g ∈ Γ_I` with `g x = x'`. In a locally orientable atlas it is the transport along every such
  `g` (`TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransport_eq_orientationTransport`), it is
  the identity from a lift to itself
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransport_self`), and lift transports compose
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransport_comp`).

So the local orientation lines at the lifts of a point of `V_I` form a system of lines identified
by a coherent family of isomorphisms, the identifications from which the line of `o_X` at that
point is formed (`TauCeti.ImplicitAtlas.virtualOrientationFiber`). In an atlas that is
not locally orientable the transport depends on `g`: in the reflection atlas `s(x) = x²`, with
`ℤ/2` acting on `X_α = ℝ` by `x ↦ -x` and trivially on `E_α`
(`TauCeti.ImplicitAtlas.not_isLocallyOrientable_reflectionAtlas`), the reflection fixes `0` and
acts by `-1` on `H₁(ℝ, ℝ ∖ {0})` and by `+1` on `E_α`, so its transport at `0` is `-1`, while that
of the identity is `1`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1–4.1.3
  (orientation lines, locally orientable implicit atlases and the virtual orientation sheaf).
-/

public section

open CategoryTheory Set

universe w

namespace TauCeti.ImplicitAtlas

variable {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type*}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}

/-! ### The orientation transport along an element of the isotropy group -/

section Transport

variable [∀ α, AddCommGroup (E α)] [∀ α, Module ℝ (E α)]
  (ρ : ∀ α, Representation ℝ (Γ α) (E α)) {I : Finset A}

/-- The **orientation transport** along `g ∈ Γ_I` from `x` to `x' = g x`: the map
`sign (det ρ_I(g)) • g_* : Hₖ(X_I, X_I ∖ {x}; ℤ) ⟶ Hₖ(X_I, X_I ∖ {x'}; ℤ)`. In degree
`n = d + dim E_I` this is the action of `g` on the orientation lines `o_x ⊗ o(E_I)^∨`, the factor
`o(E_I)^∨` being recorded by the sign by which `g` acts on it. -/
noncomputable def orientationTransport (g : (α : I) → Γ α) {x x' : T I} (hg : act I g x = x')
    (k : ℕ) :
    localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} k ⟶
      localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x'} k :=
  (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
      (Homeomorph.preimage_singleton_subset_of_apply_eq hg) k

theorem orientationTransport_def (g : (α : I) → Γ α) {x x' : T I} (hg : act I g x = x')
    (k : ℕ) :
    orientationTransport ρ g hg k =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
        localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) k :=
  (rfl)

/-- The orientation transport depends only on the group element, not on the proof that it sends
`x` to `x'`; this rewrites the element. -/
theorem orientationTransport_congr {g g' : (α : I) → Γ α} (h : g = g') {x x' : T I}
    (hg : act I g x = x') (k : ℕ) :
    orientationTransport ρ g hg k = orientationTransport ρ g' (h ▸ hg) k := by
  subst h
  rfl

/-- The orientation transport along the identity is the identity. -/
@[simp]
theorem orientationTransport_one {x : T I} (h : act I 1 x = x) (k : ℕ) :
    orientationTransport ρ 1 h k = 𝟙 _ := by
  have hs : (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) 1)) : ℤ) =
      1 := by
    simp
  rw [orientationTransport_def, hs, one_smul]
  exact localHomologyMap_eq_id _ (ContinuousMap.ext fun z ↦ by simp) _ k

/-- **Orientation transports compose**: transporting along `g` and then along `g'` is
transporting along `g' g`. -/
@[reassoc (attr := simp)]
theorem orientationTransport_comp {g g' : (α : I) → Γ α} {x x' x'' : T I}
    (hg : act I g x = x') (hg' : act I g' x' = x'') (k : ℕ) :
    orientationTransport ρ g hg k ≫ orientationTransport ρ g' hg' k =
      orientationTransport ρ (g' * g) (Homeomorph.map_mul_apply_eq hg hg') k := by
  simp only [orientationTransport_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    localHomologyMap_comp]
  -- The signs multiply, and the maps compose to the map of the product.
  have hcomp : (act I g').toContinuousMap.comp (act I g).toContinuousMap =
      (act I (g' * g)).toContinuousMap :=
    ContinuousMap.ext fun z ↦ (DFunLike.congr_fun (map_mul (act I) g' g) z).symm
  rw [← Representation.sign_det_mul, localHomologyMap_congr _ hcomp]

/-- The orientation transport along `g` from `x` to `x' = g x` is an isomorphism, with inverse
the transport along `g⁻¹`. -/
noncomputable def orientationTransportIso (g : (α : I) → Γ α) {x x' : T I}
    (hg : act I g x = x') (k : ℕ) :
    localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} k ≅
      localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x'} k where
  hom := orientationTransport ρ g hg k
  inv := orientationTransport ρ g⁻¹ (Homeomorph.map_inv_apply_eq hg) k
  hom_inv_id := by
    rw [orientationTransport_comp, orientationTransport_congr ρ (inv_mul_cancel g),
      orientationTransport_one]
  inv_hom_id := by
    rw [orientationTransport_comp, orientationTransport_congr ρ (mul_inv_cancel g),
      orientationTransport_one]

@[simp]
theorem orientationTransportIso_hom (g : (α : I) → Γ α) {x x' : T I} (hg : act I g x = x')
    (k : ℕ) : (orientationTransportIso ρ g hg k).hom = orientationTransport ρ g hg k :=
  (rfl)

@[simp]
theorem orientationTransportIso_inv (g : (α : I) → Γ α) {x x' : T I} (hg : act I g x = x')
    (k : ℕ) :
    (orientationTransportIso ρ g hg k).inv =
      orientationTransport ρ g⁻¹ (Homeomorph.map_inv_apply_eq hg) k :=
  (rfl)

/-- A sign-twisted map is the identity exactly when the map itself is the sign times the identity,
because the sign of the determinant of an element of a group is `±1`. -/
theorem orientationTransport_eq_id_iff {g : (α : I) → Γ α} {x : T I} (hg : act I g x = x)
    (k : ℕ) :
    orientationTransport ρ g hg k = 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) k =
        (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
          𝟙 _ := by
  set s : ℤ := (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ)
  have hs : s * s = 1 := Representation.sign_det_mul_self _ g
  rw [orientationTransport_def]
  constructor
  · intro h
    rw [← h, smul_smul, hs, one_smul]
  · intro h
    rw [h, smul_smul, hs, one_smul]

end Transport

variable [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  {ρ : ∀ α, Representation ℝ (Γ α) (E α)} [DecidableEq A] [∀ α, Finite (Γ α)]
  [∀ α, FiniteDimensional ℝ (E α)] [∀ I, T2Space (T I)] {X : Type*} [TopologicalSpace X] {d : ℤ}

/-! ### Local orientability through the orientation transport -/

/-- **Local orientability through the orientation transport.** An implicit atlas is locally
orientable exactly when, at every regular zero `x ∈ X_I^reg ∩ s_I⁻¹(0)`, the orientation
transport along every element of `Γ_I` fixing `x` is the identity on the local homology in the
degree `n = d + dim E_I`. -/
theorem isLocallyOrientable_iff_orientationTransport_eq_id {𝒜 : ImplicitAtlas Γ E ρ T act X d} :
    𝒜.IsLocallyOrientable ↔
      ∀ (I : Finset A) (x : T I), x ∈ 𝒜.regLocus I → x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
        ∀ (g : (α : I) → Γ α) (hg : act I g x = x) (n : ℕ),
          (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
          orientationTransport ρ g hg n = 𝟙 _ := by
  simp only [orientationTransport_eq_id_iff, isLocallyOrientable_iff]

namespace IsLocallyOrientable

variable {𝒜 : ImplicitAtlas Γ E ρ T act X d} {I : Finset A} {n : ℕ}

/-- In a locally orientable atlas the orientation transport along an element of the stabilizer of
a regular zero is the identity, in the degree `n = d + dim E_I`. -/
theorem orientationTransport_eq_id (h : 𝒜.IsLocallyOrientable) {x : T I}
    (hx : x ∈ 𝒜.regLocus I) (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) {g : (α : I) → Γ α}
    (hg : act I g x = x) (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    orientationTransport ρ g hg n = 𝟙 _ :=
  isLocallyOrientable_iff_orientationTransport_eq_id.1 h I x hx hx₀ g hg n hn

/-- **The orientation transport does not depend on the group element.** In a locally orientable
atlas, if `g` and `g'` both send the regular zero `x` to `x'`, then the orientation transports
along `g` and `g'` agree in the degree `n = d + dim E_I`. -/
theorem orientationTransport_eq (h : 𝒜.IsLocallyOrientable) {x x' : T I}
    (hx : x ∈ 𝒜.regLocus I) (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I)
    {g g' : (α : I) → Γ α} (hg : act I g x = x') (hg' : act I g' x = x')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    orientationTransport ρ g hg n = orientationTransport ρ g' hg' n := by
  -- `g'⁻¹ g` fixes `x`, so its transport is the identity, and `g = g' (g'⁻¹ g)`.
  have hfix : act I (g'⁻¹ * g) x = x :=
    Homeomorph.map_mul_apply_eq hg (Homeomorph.map_inv_apply_eq hg')
  rw [orientationTransport_congr ρ (mul_inv_cancel_left g' g).symm hg,
    ← orientationTransport_comp ρ hfix hg', h.orientationTransport_eq_id hx hx₀ hfix hn,
    Category.id_comp]

end IsLocallyOrientable

/-! ### Transport between the lifts of a point of a footprint -/

variable (𝒜 : ImplicitAtlas Γ E ρ T act X d) {I : Finset A}

/-- The **lift transport** between two lifts `x`, `x'` of the same point of the footprint `V_I`:
the orientation transport along some element `g ∈ Γ_I` with `g x = x'`, which exists because the
fibres of `ψ_∅I` are the orbits of `Γ_I`
(`TauCeti.ImplicitAtlas.Core.footprintMap_eq_footprintMap_iff`). In a locally orientable atlas it
does not depend on the choice of `g` in the degree `n = d + dim E_I`
(`TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransport_eq_orientationTransport`). -/
noncomputable def liftTransport {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I}
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (k : ℕ) :
    localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x.val} k ⟶
      localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x'.val} k :=
  orientationTransport ρ ((𝒜.footprintMap_eq_footprintMap_iff _ x x').1 h).choose
    ((𝒜.footprintMap_eq_footprintMap_iff _ x x').1 h).choose_spec.2 k

/-- The lift transport from `x` to `x'` is the orientation transport along some element
`g ∈ Γ_I` with `g x = x'`, in every degree. -/
theorem exists_liftTransport_eq {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I}
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (k : ℕ) : ∃ (g : (α : I) → Γ α) (hg : act I g x = x'),
      𝒜.liftTransport h k = orientationTransport ρ g hg k :=
  ⟨_, _, rfl⟩

/-- The lift transport between two lifts is an isomorphism, in every degree. In a locally orientable
atlas, from a regular lift and in the degree `n = d + dim E_I`, its inverse is the lift transport
back (`TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransportIso`). -/
instance isIso_liftTransport {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I}
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (k : ℕ) : IsIso (𝒜.liftTransport.{w} h k) := by
  obtain ⟨g, hg, hgx⟩ := 𝒜.exists_liftTransport_eq h k
  rw [hgx, ← orientationTransportIso_hom]
  infer_instance

/-- The lift transport from `x` to `x'`, read at an equal point `x''`, is the lift transport from
`x` to `x''`. -/
theorem liftTransport_comp_eqToHom {x x' x'' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x' = x'')
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (k : ℕ) (h' : localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) {x'.val} k =
      localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x''.val} k) :
    𝒜.liftTransport h k ≫ eqToHom h' = 𝒜.liftTransport (hx ▸ h) k := by
  subst hx
  simp

namespace IsLocallyOrientable

variable {𝒜} {n : ℕ}

/-- In a locally orientable atlas the lift transport between two regular lifts of a point of a
footprint is the orientation transport along every element of `Γ_I` relating them, in the degree
`n = d + dim E_I`. -/
theorem liftTransport_eq_orientationTransport (h𝒜 : 𝒜.IsLocallyOrientable)
    {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    {g : (α : I) → Γ α} (hg : act I g x = x')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    𝒜.liftTransport h n = orientationTransport ρ g hg n :=
  h𝒜.orientationTransport_eq hx x.property _ hg hn

/-- In a locally orientable atlas the lift transport from a regular lift to itself is the
identity, in the degree `n = d + dim E_I`. -/
@[simp]
theorem liftTransport_self (h𝒜 : 𝒜.IsLocallyOrientable)
    {x : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    𝒜.liftTransport (rfl : 𝒜.footprintMap (Finset.empty_subset I) x = _) n = 𝟙 _ := by
  rw [h𝒜.liftTransport_eq_orientationTransport hx rfl (by rw [map_one, Homeomorph.one_apply]) hn,
    orientationTransport_one]

/-- **Lift transports compose.** In a locally orientable atlas, transporting from a regular lift
`x` to `x'` and then from `x'` to `x''` is transporting from `x` to `x''`, in the degree
`n = d + dim E_I`. -/
@[reassoc]
theorem liftTransport_comp (h𝒜 : 𝒜.IsLocallyOrientable)
    {x x' x'' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (h' : 𝒜.footprintMap (Finset.empty_subset I) x' = 𝒜.footprintMap (Finset.empty_subset I) x'')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    𝒜.liftTransport h n ≫ 𝒜.liftTransport h' n = 𝒜.liftTransport (h.trans h') n := by
  obtain ⟨g, -, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ x x').1 h
  obtain ⟨g', -, hg'⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ x' x'').1 h'
  have hx' : x'.val ∈ 𝒜.regLocus I := 𝒜.mem_regLocus_of_footprintMap_eq _ h hx
  rw [h𝒜.liftTransport_eq_orientationTransport hx h hg hn,
    h𝒜.liftTransport_eq_orientationTransport hx' h' hg' hn, orientationTransport_comp,
    h𝒜.liftTransport_eq_orientationTransport hx (h.trans h') _ hn]

/-- In a locally orientable atlas, the lift transport between two regular lifts of a point of a
footprint is an isomorphism, with inverse the lift transport back, in the degree
`n = d + dim E_I`. -/
noncomputable def liftTransportIso (h𝒜 : 𝒜.IsLocallyOrientable)
    {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x.val} n ≅
      localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x'.val} n where
  hom := 𝒜.liftTransport h n
  inv := 𝒜.liftTransport h.symm n
  hom_inv_id := by rw [h𝒜.liftTransport_comp hx h h.symm hn, h𝒜.liftTransport_self hx hn]
  inv_hom_id := by
    have hx' : x'.val ∈ 𝒜.regLocus I := 𝒜.mem_regLocus_of_footprintMap_eq _ h hx
    rw [h𝒜.liftTransport_comp hx' h.symm h hn, h𝒜.liftTransport_self hx' hn]

@[simp]
theorem liftTransportIso_hom (h𝒜 : 𝒜.IsLocallyOrientable)
    {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    (h𝒜.liftTransportIso hx h hn).hom = 𝒜.liftTransport h n :=
  (rfl)

@[simp]
theorem liftTransportIso_inv (h𝒜 : 𝒜.IsLocallyOrientable)
    {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    (h𝒜.liftTransportIso hx h hn).inv = 𝒜.liftTransport h.symm n :=
  (rfl)

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
