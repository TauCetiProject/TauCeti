/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Basic

/-!
# Formal module laws and changes of coordinate

A *formal `A`-module law* over an `A`-algebra `R` (`TauCeti.FormalModuleLaw A R`) is a formal
group law `F` over `R` together with a formal `A`-module structure on it: the law and all the
action series `[a]`, written in one formal parameter. Changing the parameter by a formal
coordinate `φ = u X + ⋯` transports both, to the law `φ • F` and the action series
`φ ∘ [a] ∘ φ⁻¹`. This is a left action of the group of formal coordinates
(`TauCeti.FormalModuleLaw.instMulActionFormalCoordinate`), extending the action on formal group
laws of `TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic`, and it commutes with base change
of the coefficient algebra.

Two formal module laws lie in the same orbit exactly when they are isomorphic formal modules:
`φ • L = L'` precisely when the series of `φ` is a homomorphism of formal `A`-modules from `L` to
`L'` (`TauCeti.FormalModuleLaw.smul_eq_iff_exists_hom`). In particular the stabilizer of `L` is
its group of automorphisms as a formal `A`-module, written as coordinates
(`TauCeti.FormalModuleLaw.mem_stabilizer_iff_exists_hom`). Formal module laws
and this action are the setting of the deformation theory of formal modules, in which the special
fibre of a lift is marked by a coordinate change over the residue ring.

## Main definitions

* `TauCeti.FormalModuleLaw A R`: a formal group law over `R` with a formal `A`-module structure.
* `TauCeti.FormalModuleLaw.map`: base change along a homomorphism of `A`-algebras.
* `TauCeti.FormalModuleLaw.instMulActionFormalCoordinate`: the action of formal coordinates.
* `TauCeti.FormalModuleLaw.smulHom`: the isomorphism of formal modules `φ : L → φ • L`.
* `TauCeti.FormalModuleLaw.homOfSMulEq`: the homomorphism `L → L'` given by `φ` when
  `φ • L = L'`.

## Main results

* `TauCeti.FormalModuleLaw.act_smul_toPowerSeries`: the action series of `φ • L` are
  `φ ∘ [a] ∘ φ⁻¹`.
* `TauCeti.FormalModuleLaw.map_smul`: changing coordinates commutes with base change.
* `TauCeti.FormalModuleLaw.smul_eq_iff_exists_hom`: `φ • L = L'` exactly when `φ` underlies a
  homomorphism of formal modules from `L` to `L'`.
* `TauCeti.FormalModuleLaw.mem_stabilizer_iff_exists_hom`: the stabilizer of `L` consists of its
  automorphisms as a formal module.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), 49–59, §1.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, §1.
-/

public section

noncomputable section

open PowerSeries

namespace TauCeti

/-- A *formal `A`-module law* over an `A`-algebra `R`: a formal group law over `R`, in a fixed
formal parameter, together with a formal `A`-module structure on it. -/
structure FormalModuleLaw (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] where
  /-- The formal group law. -/
  formalGroup : FormalGroup R
  /-- The formal `A`-module structure on the law. -/
  formalModule : FormalModule A formalGroup

namespace FormalModuleLaw

variable {A R S T : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
  [CommRing T] [Algebra A T]

/-- A formal module law is determined by its group law and its action series. -/
@[ext]
theorem ext {L L' : FormalModuleLaw A R} (h : L.formalGroup = L'.formalGroup)
    (h' : ∀ a, (L.formalModule.act a).toPowerSeries = (L'.formalModule.act a).toPowerSeries) :
    L = L' := by
  obtain ⟨F, ρ⟩ := L
  obtain ⟨F', ρ'⟩ := L'
  obtain rfl : F = F' := h
  obtain rfl : ρ = ρ' := FormalModule.ext h'
  rfl

/-! ### Base change -/

section Map

/-- Base change of a formal module law along a homomorphism `f : R →ₐ[A] S` of `A`-algebras:
the law and every action series are mapped by `f`. -/
def map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) : FormalModuleLaw A S :=
  ⟨L.formalGroup.map f, L.formalModule.map f⟩

@[simp]
theorem formalGroup_map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) :
    (L.map f).formalGroup = L.formalGroup.map f := (rfl)

@[simp]
theorem act_map_toPowerSeries (L : FormalModuleLaw A R) (f : R →ₐ[A] S) (a : A) :
    ((L.map f).formalModule.act a).toPowerSeries =
      (L.formalModule.act a).toPowerSeries.map (f : R →+* S) := by
  simp [map]

/-- Base change along the identity does nothing. -/
@[simp]
theorem map_id (L : FormalModuleLaw A R) : L.map (AlgHom.id A R) = L := by
  refine ext ?_ fun a ↦ ?_ <;> simp

/-- Successive base changes agree with base change along the composite. -/
@[simp]
theorem map_map (L : FormalModuleLaw A R) (f : R →ₐ[A] S) (g : S →ₐ[A] T) :
    (L.map f).map g = L.map (g.comp f) := by
  refine ext ?_ fun a ↦ ?_
  · simp [FormalGroup.map_comp, AlgHom.comp_toRingHom]
  · simp [AlgHom.comp_toRingHom, PowerSeries.map_comp]

end Map

/-! ### Change of coordinate -/

section Smul

/-- Change of coordinate on a formal module law: the law becomes `φ • F` and each action series
becomes `φ ∘ [a] ∘ φ⁻¹`, the transport of the structure along the isomorphism `φ : F ≅ φ • F`. -/
instance : SMul (FormalCoordinate R) (FormalModuleLaw A R) where
  smul φ L := ⟨φ • L.formalGroup, L.formalModule.conj (FormalGroup.smulIso φ L.formalGroup)⟩

private theorem smul_def (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    φ • L = ⟨φ • L.formalGroup, L.formalModule.conj (FormalGroup.smulIso φ L.formalGroup)⟩ :=
  (rfl)

@[simp]
theorem formalGroup_smul (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (φ • L).formalGroup = φ • L.formalGroup := (rfl)

/-- The action series of `φ • L` are `φ ∘ [a] ∘ φ⁻¹`. -/
theorem act_smul_toPowerSeries (φ : FormalCoordinate R) (L : FormalModuleLaw A R) (a : A) :
    ((φ • L).formalModule.act a).toPowerSeries =
      subst (subst φ⁻¹.toPowerSeries (L.formalModule.act a).toPowerSeries) φ.toPowerSeries := by
  rw [smul_def]
  simp

/-- The coordinate `φ` as a homomorphism of formal modules from `L` to `φ • L`; it is an
isomorphism, with inverse series `φ⁻¹`. -/
def smulHom (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    FormalModule.Hom L.formalModule (φ • L).formalModule :=
  L.formalModule.conjHom (FormalGroup.smulIso φ L.formalGroup)

@[simp]
theorem smulHom_toPowerSeries (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (smulHom φ L).toPowerSeries = φ.toPowerSeries := by
  simp [smulHom]

/-- If `φ • L = L'`, the series of `φ` is a homomorphism of formal modules from `L` to `L'`. -/
def homOfSMulEq {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R} (h : φ • L = L') :
    FormalModule.Hom L.formalModule L'.formalModule :=
  h ▸ smulHom φ L

@[simp]
theorem homOfSMulEq_toPowerSeries {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R}
    (h : φ • L = L') : (homOfSMulEq h).toPowerSeries = φ.toPowerSeries := by
  subst h
  exact smulHom_toPowerSeries φ L

/-- **Coordinate changes are the isomorphisms of formal modules**: `φ • L = L'` exactly when the
series of `φ` underlies a homomorphism of formal `A`-modules from `L` to `L'`. -/
theorem smul_eq_iff_exists_hom {φ : FormalCoordinate R} {L L' : FormalModuleLaw A R} :
    φ • L = L' ↔
      ∃ e : FormalModule.Hom L.formalModule L'.formalModule, e.toPowerSeries = φ.toPowerSeries := by
  refine ⟨fun h ↦ ⟨homOfSMulEq h, homOfSMulEq_toPowerSeries h⟩, fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨F, ρ⟩ := L
  obtain ⟨F', ρ'⟩ := L'
  obtain rfl : φ • F = F' := e.toFormalGroupHom.smul_eq he
  have hφ : (FormalGroup.smulIso φ F).toHom = e.toFormalGroupHom :=
    FormalGroupHom.ext (by simp [he])
  -- the transported structure is the only one with which `φ` commutes
  obtain rfl : ρ' = ρ.conj (FormalGroup.smulIso φ F) :=
    (ρ.eq_conj_iff _ ρ').mpr fun a ↦ by rw [hφ]; exact e.comp_act a
  exact smul_def φ _

/-- Formal coordinates act on formal module laws by change of coordinate. -/
instance instMulActionFormalCoordinate : MulAction (FormalCoordinate R) (FormalModuleLaw A R) where
  one_smul L := smul_eq_iff_exists_hom.mpr ⟨FormalModule.Hom.id L.formalModule, by simp⟩
  mul_smul φ ψ L := smul_eq_iff_exists_hom.mpr
    ⟨(smulHom φ (ψ • L)).comp (smulHom ψ L), by simp⟩

/-- The stabilizer of `L` consists of its automorphisms as a formal `A`-module: `φ` fixes `L`
exactly when the series of `φ` underlies an endomorphism of formal modules of `L`. -/
theorem mem_stabilizer_iff_exists_hom {φ : FormalCoordinate R} {L : FormalModuleLaw A R} :
    φ ∈ MulAction.stabilizer (FormalCoordinate R) L ↔
      ∃ e : FormalModule.Hom L.formalModule L.formalModule, e.toPowerSeries = φ.toPowerSeries :=
  MulAction.mem_stabilizer_iff.trans smul_eq_iff_exists_hom

/-- Changing coordinates commutes with base change: for `f : R →ₐ[A] S`, the base change of
`φ • L` is the base change of `φ` acting on the base change of `L`. -/
theorem map_smul (f : R →ₐ[A] S) (φ : FormalCoordinate R) (L : FormalModuleLaw A R) :
    (φ • L).map f = FormalCoordinate.map (f : R →+* S) φ • L.map f := by
  refine ext (FormalGroup.map_smul _ φ L.formalGroup) fun a ↦ ?_
  have ha := (L.formalModule.act a).hasSubst
  -- move the outer substitution of `φ⁻¹` outside on both sides, then map the coefficients
  rw [act_map_toPowerSeries, act_smul_toPowerSeries, act_smul_toPowerSeries, ← map_inv,
    ← subst_comp_subst_apply ha φ⁻¹.hasSubst,
    ← subst_comp_subst_apply ((L.map f).formalModule.act a).hasSubst
      (FormalCoordinate.map _ φ⁻¹).hasSubst,
    act_map_toPowerSeries, FormalCoordinate.toPowerSeries_map, FormalCoordinate.toPowerSeries_map]
  -- `PowerSeries.map` is `MvPowerSeries.map` on the unit index type.
  exact (PowerSeries.map_subst φ⁻¹.hasSubst _).trans (congrArg _ (PowerSeries.map_subst ha _))

end Smul

end FormalModuleLaw

end TauCeti
