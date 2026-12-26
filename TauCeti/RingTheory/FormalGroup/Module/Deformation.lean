/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RingTheory.FormalGroup.Deformation.Marked
public import TauCeti.RingTheory.FormalGroup.Module.Law
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Marked deformations of formal modules

Fix a commutative ring `O`, an `O`-algebra map `π : A →ₐ[O] k` (typically the residue map of a
local `O`-algebra `A` with residue field `k`) and a formal `O`-module law `L₀` over `k`. A
*marked lift* of `L₀` along `π` (`TauCeti.MarkedFormalModuleLift π L₀`) is a formal `O`-module
law `G` over `A` together with an `O`-linear isomorphism `ι` from its reduction `G ⊗_A k` to
`L₀`, the *marking*. The marking is encoded by its formal coordinate, with the equation that
transporting the reduced law along it gives `L₀`
(`TauCeti.FormalModuleLaw.smul_eq_iff_exists_hom` identifies such coordinates with the
`O`-linear isomorphisms). Changing the coordinate of `G` by `φ` over `A` changes the marking by
the inverse of the reduction of `φ`, so the marked special fibre itself is retained, not merely
its isomorphism class. The orbits are the *marked deformations*
`TauCeti.MarkedFormalModuleDeformation π L₀`: two marked lifts give the same deformation exactly
when an isomorphism of formal `O`-modules over `A` joins them whose reduction is compatible with
the two markings (`TauCeti.MarkedFormalModuleDeformation.mk_eq_mk_iff_exists_hom`).

Deformations are functorial under `O`-algebra maps compatible with the maps to `k`, and the
`O`-linear automorphisms of `L₀`, which are the stabilizer of `L₀` under coordinate changes over
`k`, act on them by composing the marking. Forgetting the action gives a marked deformation of
the underlying formal group law (`TauCeti.MarkedFormalGroupDeformation`); isomorphisms of
deformations of formal modules must moreover commute with every action series `[a]`.

Lifts exist when `π` has a section, and over `k` itself there is exactly one marked deformation.
No completeness, height or locality hypothesis is used here; these enter in lifting along small
extensions, rigidity and representability.

## Main definitions

* `TauCeti.MarkedFormalModuleLift π L₀`: a formal `O`-module law over `A` with a marking of its
  reduction along `π`.
* `TauCeti.MarkedFormalModuleLift.markingHom`: the marking as a homomorphism of formal modules.
* `TauCeti.MarkedFormalModuleDeformation π L₀`: marked lifts modulo coordinate changes over `A`.
* `TauCeti.MarkedFormalModuleDeformation.map`: base change of deformations.
* `TauCeti.MarkedFormalModuleDeformation.toMarkedFormalGroupDeformation`: the underlying
  marked deformation of formal group laws.

## Main results

* `TauCeti.MarkedFormalModuleDeformation.mk_eq_mk_iff_exists_hom`: marked lifts give the same
  deformation exactly when a formal-module isomorphism compatible with the markings joins them.
* `TauCeti.MarkedFormalModuleDeformation.map_id`, `TauCeti.MarkedFormalModuleDeformation.map_comp`:
  functoriality of base change.
* `TauCeti.MarkedFormalModuleDeformation.map_smul`: base change commutes with the action of the
  automorphisms of `L₀`.
* `TauCeti.MarkedFormalModuleDeformation.nonempty_of_section`: lifts exist along a map with a
  section.
* `TauCeti.MarkedFormalModuleDeformation.instUniqueId`: over `k` itself there is exactly one
  marked deformation.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), 49–59, §2.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, §§1–3.
* J.-K. Yu, *On the moduli of quasi-canonical liftings*, Compositio Math. 96 (1995), 293–321,
  §2.
-/

public section

noncomputable section

namespace TauCeti

variable {O A B C k : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
  [CommRing C] [Algebra O C] [CommRing k] [Algebra O k]

/-- A *marked lift* of the formal `O`-module law `L₀` over `k` along `π : A →ₐ[O] k`: a formal
`O`-module law over `A` with an `O`-linear isomorphism from its reduction along `π` to `L₀`. The
marking is encoded by its coordinate, with the equation that transporting the reduced law along
it gives `L₀`. -/
@[ext]
structure MarkedFormalModuleLift (π : A →ₐ[O] k) (L₀ : FormalModuleLaw O k) where
  /-- The formal module law before reduction. -/
  law : FormalModuleLaw O A
  /-- The coordinate of the special-fibre marking. -/
  marking : FormalCoordinate k
  /-- The marking transports the reduced law, with its action, to `L₀`. -/
  smul_map_eq : marking • law.map π = L₀

namespace MarkedFormalModuleLift

variable {π : A →ₐ[O] k} {ρ : B →ₐ[O] k} {τ : C →ₐ[O] k} {L₀ : FormalModuleLaw O k}

/-! ### The marking -/

/-- The marking as a homomorphism of formal `O`-modules from the reduction to `L₀`; it is an
isomorphism, since its linear coefficient is a unit. -/
def markingHom (L : MarkedFormalModuleLift π L₀) :
    FormalModule.Hom (L.law.map π).formalModule L₀.formalModule :=
  FormalModuleLaw.homOfSMulEq L.smul_map_eq

@[simp]
theorem markingHom_toPowerSeries (L : MarkedFormalModuleLift π L₀) :
    L.markingHom.toPowerSeries = L.marking.toPowerSeries :=
  FormalModuleLaw.homOfSMulEq_toPowerSeries _

/-- The marking homomorphism is an isomorphism: its linear coefficient is a unit. -/
theorem isUnit_coeff_one_markingHom (L : MarkedFormalModuleLift π L₀) :
    IsUnit (PowerSeries.coeff 1 L.markingHom.toPowerSeries) := by
  simpa using L.marking.isUnit_coeff_one

/-- A law together with an `O`-linear isomorphism from its reduction to `L₀` is a marked lift. -/
def ofHom (L : FormalModuleLaw O A)
    (e : FormalModule.Hom (L.map π).formalModule L₀.formalModule)
    (he : IsUnit (PowerSeries.coeff 1 e.toPowerSeries)) : MarkedFormalModuleLift π L₀ where
  law := L
  marking := (e.toFormalGroupHom.toIso he).toFormalCoordinate
  smul_map_eq := FormalModuleLaw.smul_eq_iff_exists_hom.mpr
    ⟨e, by rw [FormalGroupIso.toFormalCoordinate_toPowerSeries, FormalGroupHom.toIso_toHom]⟩

@[simp]
theorem law_ofHom (L : FormalModuleLaw O A)
    (e : FormalModule.Hom (L.map π).formalModule L₀.formalModule)
    (he : IsUnit (PowerSeries.coeff 1 e.toPowerSeries)) : (ofHom L e he).law = L := (rfl)

@[simp]
theorem marking_ofHom_toPowerSeries (L : FormalModuleLaw O A)
    (e : FormalModule.Hom (L.map π).formalModule L₀.formalModule)
    (he : IsUnit (PowerSeries.coeff 1 e.toPowerSeries)) :
    (ofHom L e he).marking.toPowerSeries = e.toPowerSeries := by
  simp [ofHom]

/-- The marking of the lift built from `e` is `e`. -/
@[simp]
theorem markingHom_ofHom (L : FormalModuleLaw O A)
    (e : FormalModule.Hom (L.map π).formalModule L₀.formalModule)
    (he : IsUnit (PowerSeries.coeff 1 e.toPowerSeries)) :
    (ofHom L e he).markingHom = (law_ofHom L e he).symm ▸ e := by
  -- The cast is along an equation of laws, so it does not change the underlying series.
  have cast_toPowerSeries (L' : FormalModuleLaw O A) (h : L = L') :
      (h ▸ e : FormalModule.Hom (L'.map π).formalModule L₀.formalModule).toPowerSeries =
        e.toPowerSeries := by
    subst h
    rfl
  exact FormalModule.Hom.ext <| (markingHom_toPowerSeries _).trans <|
    (marking_ofHom_toPowerSeries L e he).trans (cast_toPowerSeries _ (law_ofHom L e he).symm).symm

/-- A marked lift is recovered from its law and its marking as a homomorphism. -/
@[simp]
theorem ofHom_markingHom (L : MarkedFormalModuleLift π L₀) :
    ofHom L.law L.markingHom L.isUnit_coeff_one_markingHom = L :=
  MarkedFormalModuleLift.ext (law_ofHom _ _ _) (FormalCoordinate.ext (by simp))

/-! ### Changes of coordinate -/

/-- Change coordinates on the lifted law and precompose the marking with the inverse reduced
coordinate, so that the marked special fibre is retained. -/
instance : SMul (FormalCoordinate A) (MarkedFormalModuleLift π L₀) where
  smul φ L :=
    { law := φ • L.law
      marking := L.marking * (FormalCoordinate.map (π : A →+* k) φ)⁻¹
      smul_map_eq := by
        rw [FormalModuleLaw.map_smul, mul_smul, inv_smul_smul, L.smul_map_eq] }

@[simp]
theorem law_smul (φ : FormalCoordinate A) (L : MarkedFormalModuleLift π L₀) :
    (φ • L).law = φ • L.law := (rfl)

@[simp]
theorem marking_smul (φ : FormalCoordinate A) (L : MarkedFormalModuleLift π L₀) :
    (φ • L).marking = L.marking * (FormalCoordinate.map (π : A →+* k) φ)⁻¹ := (rfl)

/-- Changes of coordinate act on marked lifts, retaining the marked special fibre. -/
instance : MulAction (FormalCoordinate A) (MarkedFormalModuleLift π L₀) where
  one_smul L := MarkedFormalModuleLift.ext (one_smul _ L.law) (by simp)
  mul_smul φ ψ L := MarkedFormalModuleLift.ext (mul_smul φ ψ L.law) (by simp [mul_assoc])

/-! ### Automorphisms of the special fibre -/

/-- The `O`-linear automorphisms of `L₀`, the stabilizer of `L₀` among coordinate changes over
`k`, act on marked lifts by composing the marking. -/
instance : SMul (MulAction.stabilizer (FormalCoordinate k) L₀) (MarkedFormalModuleLift π L₀) where
  smul ψ L :=
    { law := L.law
      marking := ψ * L.marking
      smul_map_eq := by rw [mul_smul, L.smul_map_eq, MulAction.mem_stabilizer_iff.mp ψ.prop] }

@[simp]
theorem law_stabilizer_smul (ψ : MulAction.stabilizer (FormalCoordinate k) L₀)
    (L : MarkedFormalModuleLift π L₀) : (ψ • L).law = L.law := (rfl)

@[simp]
theorem marking_stabilizer_smul (ψ : MulAction.stabilizer (FormalCoordinate k) L₀)
    (L : MarkedFormalModuleLift π L₀) : (ψ • L).marking = ψ * L.marking := (rfl)

/-- The automorphisms of `L₀` act on marked lifts. -/
instance : MulAction (MulAction.stabilizer (FormalCoordinate k) L₀)
    (MarkedFormalModuleLift π L₀) where
  one_smul L := MarkedFormalModuleLift.ext (rfl) (by simp)
  mul_smul ψ ψ' L := MarkedFormalModuleLift.ext (rfl) (by simp [mul_assoc])

/-- Composing the marking commutes with changing coordinates over `A`. -/
instance : SMulCommClass (MulAction.stabilizer (FormalCoordinate k) L₀) (FormalCoordinate A)
    (MarkedFormalModuleLift π L₀) where
  smul_comm ψ φ L := MarkedFormalModuleLift.ext (rfl) (by simp [mul_assoc])

/-! ### Base change -/

/-- Extend coefficients along `f : A →ₐ[O] B` compatible with the maps to `k`, keeping the
marking. -/
def map (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B) (hf : ρ.comp f = π) :
    MarkedFormalModuleLift ρ L₀ where
  law := L.law.map f
  marking := L.marking
  smul_map_eq := by rw [FormalModuleLaw.map_map, hf, L.smul_map_eq]

@[simp]
theorem law_map (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B) (hf : ρ.comp f = π) :
    (L.map f hf).law = L.law.map f := (rfl)

@[simp]
theorem marking_map (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B) (hf : ρ.comp f = π) :
    (L.map f hf).marking = L.marking := (rfl)

/-- Base change commutes with changes of coordinate and their effect on markings. -/
@[simp]
theorem map_smul (φ : FormalCoordinate A) (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B)
    (hf : ρ.comp f = π) :
    (φ • L).map f hf = FormalCoordinate.map (f : A →+* B) φ • L.map f hf := by
  refine MarkedFormalModuleLift.ext (FormalModuleLaw.map_smul f φ L.law) ?_
  simp [← FormalCoordinate.map_comp, ← AlgHom.comp_toRingHom, hf]

/-- Base change commutes with the action of the automorphisms of `L₀`. -/
@[simp]
theorem map_stabilizer_smul (ψ : MulAction.stabilizer (FormalCoordinate k) L₀)
    (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B) (hf : ρ.comp f = π) :
    (ψ • L).map f hf = ψ • L.map f hf := (rfl)

@[simp]
theorem map_id (L : MarkedFormalModuleLift π L₀) (h : π.comp (AlgHom.id O A) = π) :
    L.map (AlgHom.id O A) h = L :=
  MarkedFormalModuleLift.ext (FormalModuleLaw.map_id L.law) (rfl)

@[simp]
theorem map_comp (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B) (hf : ρ.comp f = π)
    (g : B →ₐ[O] C) (hg : τ.comp g = ρ) :
    (L.map f hf).map g hg = L.map (g.comp f) (by rw [← AlgHom.comp_assoc, hg, hf]) :=
  MarkedFormalModuleLift.ext (FormalModuleLaw.map_map L.law f g) (rfl)

/-- A section `s` of `π` gives the lift of `L₀` by base change along `s`, with the identity
marking. -/
def ofSection (L₀ : FormalModuleLaw O k) (π : A →ₐ[O] k) (s : k →ₐ[O] A)
    (hs : π.comp s = AlgHom.id O k) : MarkedFormalModuleLift π L₀ where
  law := L₀.map s
  marking := 1
  smul_map_eq := by rw [one_smul, FormalModuleLaw.map_map, hs, FormalModuleLaw.map_id]

@[simp]
theorem law_ofSection (L₀ : FormalModuleLaw O k) (π : A →ₐ[O] k) (s : k →ₐ[O] A)
    (hs : π.comp s = AlgHom.id O k) : (ofSection L₀ π s hs).law = L₀.map s := (rfl)

@[simp]
theorem marking_ofSection (L₀ : FormalModuleLaw O k) (π : A →ₐ[O] k) (s : k →ₐ[O] A)
    (hs : π.comp s = AlgHom.id O k) : (ofSection L₀ π s hs).marking = 1 := (rfl)

/-! ### The underlying marked formal group lift -/

/-- Forget the action: the underlying marked lift of the formal group law of `L₀`. -/
def toMarkedFormalGroupLift (L : MarkedFormalModuleLift π L₀) :
    MarkedFormalGroupLift (π : A →+* k) L₀.formalGroup where
  formalGroup := L.law.formalGroup
  isComm := L.law.formalModule.isComm
  marking := L.marking
  smul_map_eq := by
    simpa using congrArg FormalModuleLaw.formalGroup L.smul_map_eq

@[simp]
theorem formalGroup_toMarkedFormalGroupLift (L : MarkedFormalModuleLift π L₀) :
    L.toMarkedFormalGroupLift.formalGroup = L.law.formalGroup := (rfl)

@[simp]
theorem marking_toMarkedFormalGroupLift (L : MarkedFormalModuleLift π L₀) :
    L.toMarkedFormalGroupLift.marking = L.marking := (rfl)

/-- Forgetting the action commutes with changes of coordinate. -/
@[simp]
theorem toMarkedFormalGroupLift_smul (φ : FormalCoordinate A) (L : MarkedFormalModuleLift π L₀) :
    (φ • L).toMarkedFormalGroupLift = φ • L.toMarkedFormalGroupLift :=
  MarkedFormalGroupLift.ext (rfl) (rfl)

/-- Forgetting the action commutes with base change. -/
@[simp]
theorem toMarkedFormalGroupLift_map (L : MarkedFormalModuleLift π L₀) (f : A →ₐ[O] B)
    (hf : ρ.comp f = π) :
    (L.map f hf).toMarkedFormalGroupLift =
      L.toMarkedFormalGroupLift.map (f : A →+* B) (by rw [← AlgHom.comp_toRingHom, hf]) :=
  MarkedFormalGroupLift.ext (by simp) (by simp)

end MarkedFormalModuleLift

/-- *Marked deformations* of the formal `O`-module law `L₀` along `π`: marked lifts modulo all
coordinate changes over `A`, each acting on the law and precomposing the marking with the inverse
reduced coordinate. -/
abbrev MarkedFormalModuleDeformation (π : A →ₐ[O] k) (L₀ : FormalModuleLaw O k) :=
  MulAction.orbitRel.Quotient (FormalCoordinate A) (MarkedFormalModuleLift π L₀)

namespace MarkedFormalModuleDeformation

variable {π : A →ₐ[O] k} {ρ : B →ₐ[O] k} {τ : C →ₐ[O] k} {L₀ : FormalModuleLaw O k}

/-- Two marked lifts give the same deformation precisely when a change of coordinate carries
one law to the other and is compatible with the markings. -/
theorem mk_eq_mk_iff (L L' : MarkedFormalModuleLift π L₀) :
    (⟦L⟧ : MarkedFormalModuleDeformation π L₀) = ⟦L'⟧ ↔
      ∃ φ : FormalCoordinate A, φ • L.law = L'.law ∧
        L'.marking * FormalCoordinate.map (π : A →+* k) φ = L.marking := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, congrArg MarkedFormalModuleLift.law hφ, ?_⟩
    rw [← hφ, MarkedFormalModuleLift.marking_smul, inv_mul_cancel_right]
  · rintro ⟨φ, hL, hmark⟩
    refine ⟨φ, MarkedFormalModuleLift.ext hL ?_⟩
    simpa using (eq_mul_inv_iff_mul_eq.mpr hmark).symm

/-- **Marked deformations are lifts modulo marked isomorphisms**: two marked lifts give the
same deformation exactly when an isomorphism of formal `O`-modules over `A` joins them whose
reduction is compatible with the two markings. -/
theorem mk_eq_mk_iff_exists_hom (L L' : MarkedFormalModuleLift π L₀) :
    (⟦L⟧ : MarkedFormalModuleDeformation π L₀) = ⟦L'⟧ ↔
      ∃ φ : FormalCoordinate A,
        (∃ e : FormalModule.Hom L.law.formalModule L'.law.formalModule,
          e.toPowerSeries = φ.toPowerSeries) ∧
        L'.marking * FormalCoordinate.map (π : A →+* k) φ = L.marking := by
  simp_rw [mk_eq_mk_iff, FormalModuleLaw.smul_eq_iff_exists_hom]

/-- Base change of marked deformations along `f : A →ₐ[O] B` compatible with the maps to `k`. -/
def map (f : A →ₐ[O] B) (hf : ρ.comp f = π) :
    MarkedFormalModuleDeformation π L₀ → MarkedFormalModuleDeformation ρ L₀ :=
  MulActionHom.orbitRelQuotientMap (σ := FormalCoordinate.map (f : A →+* B))
    ⟨fun L ↦ L.map f hf, fun φ L ↦ L.map_smul φ f hf⟩

@[simp]
theorem map_mk (f : A →ₐ[O] B) (hf : ρ.comp f = π) (L : MarkedFormalModuleLift π L₀) :
    map f hf ⟦L⟧ = ⟦L.map f hf⟧ :=
  MulActionHom.orbitRelQuotientMap_mk _ L

@[simp]
theorem map_id (h : π.comp (AlgHom.id O A) = π) (x : MarkedFormalModuleDeformation π L₀) :
    map (AlgHom.id O A) h x = x :=
  Quotient.inductionOn x fun L ↦ by rw [map_mk, L.map_id h]

@[simp]
theorem map_comp (f : A →ₐ[O] B) (hf : ρ.comp f = π) (g : B →ₐ[O] C) (hg : τ.comp g = ρ)
    (x : MarkedFormalModuleDeformation π L₀) :
    map g hg (map f hf x) = map (g.comp f) (by rw [← AlgHom.comp_assoc, hg, hf]) x :=
  Quotient.inductionOn x fun L ↦ by rw [map_mk, map_mk, map_mk, L.map_comp f hf g hg]

/-- Base change commutes with the action of the automorphisms of `L₀` on deformations. -/
@[simp]
theorem map_smul (f : A →ₐ[O] B) (hf : ρ.comp f = π)
    (ψ : MulAction.stabilizer (FormalCoordinate k) L₀) (x : MarkedFormalModuleDeformation π L₀) :
    map f hf (ψ • x) = ψ • map f hf x :=
  Quotient.inductionOn x fun L ↦ by
    rw [MulAction.orbitRel.Quotient.smul_mk, map_mk, map_mk,
      MarkedFormalModuleLift.map_stabilizer_smul, MulAction.orbitRel.Quotient.smul_mk]

/-- Forget the action: the underlying marked deformation of the formal group law of `L₀`. -/
def toMarkedFormalGroupDeformation :
    MarkedFormalModuleDeformation π L₀ →
      MarkedFormalGroupDeformation (π : A →+* k) L₀.formalGroup :=
  MulActionHom.orbitRelQuotientMap (σ := id)
    ⟨MarkedFormalModuleLift.toMarkedFormalGroupLift,
      MarkedFormalModuleLift.toMarkedFormalGroupLift_smul⟩

@[simp]
theorem toMarkedFormalGroupDeformation_mk (L : MarkedFormalModuleLift π L₀) :
    toMarkedFormalGroupDeformation (⟦L⟧ : MarkedFormalModuleDeformation π L₀) =
      ⟦L.toMarkedFormalGroupLift⟧ :=
  MulActionHom.orbitRelQuotientMap_mk _ L

/-- Forgetting the action is natural under base change. -/
@[simp]
theorem toMarkedFormalGroupDeformation_map (f : A →ₐ[O] B) (hf : ρ.comp f = π)
    (x : MarkedFormalModuleDeformation π L₀) :
    toMarkedFormalGroupDeformation (map f hf x) =
      MarkedFormalGroupDeformation.map (f : A →+* B) (by rw [← AlgHom.comp_toRingHom, hf])
        (toMarkedFormalGroupDeformation x) := by
  induction x using Quotient.inductionOn with | _ L =>
  simp only [map_mk, toMarkedFormalGroupDeformation_mk, MarkedFormalGroupDeformation.map_mk]
  exact congrArg Quotient.mk'' (MarkedFormalModuleLift.toMarkedFormalGroupLift_map L f hf)

/-- If `π` has a section, `L₀` has a marked lift along `π`. -/
theorem nonempty_of_section (L₀ : FormalModuleLaw O k) (π : A →ₐ[O] k) (s : k →ₐ[O] A)
    (hs : π.comp s = AlgHom.id O k) : Nonempty (MarkedFormalModuleDeformation π L₀) :=
  ⟨⟦MarkedFormalModuleLift.ofSection L₀ π s hs⟧⟩

/-- Over `k` itself there is exactly one marked deformation: every marked lift along the identity
is carried to `L₀` with the identity marking by its own marking. -/
instance instUniqueId : Unique (MarkedFormalModuleDeformation (AlgHom.id O k) L₀) where
  default :=
    ⟦MarkedFormalModuleLift.ofSection L₀ (AlgHom.id O k) (AlgHom.id O k) (AlgHom.comp_id _)⟧
  uniq x := by
    induction x using Quotient.inductionOn with | _ L =>
    refine (mk_eq_mk_iff _ _).mpr ⟨L.marking, ?_, ?_⟩
    · rw [MarkedFormalModuleLift.law_ofSection, FormalModuleLaw.map_id]
      simpa using L.smul_map_eq
    · rw [MarkedFormalModuleLift.marking_ofSection, one_mul]
      simp [FormalCoordinate.map_id]

end MarkedFormalModuleDeformation

end TauCeti
