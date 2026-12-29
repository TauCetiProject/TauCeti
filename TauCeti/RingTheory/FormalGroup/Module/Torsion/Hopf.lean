/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Module.Torsion.Basic
import TauCeti.Algebra.Bialgebra.Hom.Convolution

/-!
# The Hopf algebras of torsion of a formal module

Let `ρ` be a formal `O`-module on a formal group law `F` over a complete local `O`-algebra `R`. If a
scalar `a` acts by an isogeny, that is, if `[a]` is nonzero modulo the maximal ideal of `R`, then
the torsion algebra `ρ.TorsionAlgebra a = R⟦X⟧ ⧸ ([a])` is a finite free cocommutative Hopf algebra,
by `TauCeti.RingTheory.FormalGroup.Hom.Kernel` applied to `[a]`. If `O` is a discrete valuation ring
and `ρ` has finite height, every nonzero `a` acts by an isogeny
(`TauCeti.FormalModule.isIsogeny_act`).

This file shows that the maps between torsion algebras are homomorphisms of Hopf algebras: the
quotient maps for `F[a] ⊆ F[b]`, the maps for multiplication by `b` from `F[a b]` to `F[a]`, and the
maps `F[a] → G[a]` induced by homomorphisms of formal modules. In each case the scalars of both
torsion levels are required to act by isogenies on their formal modules, since the other torsion
algebras have no Hopf algebra structure here. The scalars `O` act on `F[a]` through `O ⧸ (a)`.

## Main definitions

* `TauCeti.FormalModule.TorsionAlgebra.factorBialgHom`,
  `TauCeti.FormalModule.TorsionAlgebra.actMapBialgHom` and
  `TauCeti.FormalModule.Hom.torsionBialgHom`: the maps between torsion algebras as homomorphisms of
  Hopf algebras.
* `TauCeti.FormalModule.torsionAction`: the action of `O ⧸ (a)` on `ρ.TorsionAlgebra a`.

## Main results

* `TauCeti.FormalModule.toConv_torsionAction_zero`,
  `TauCeti.FormalModule.toConv_torsionAction_add`: the action of `O ⧸ (a)` is additive for the group
  structure of the torsion.

## References

* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, Definition 2.2 and the discussion of height, pp. 60–61.
-/

public section

noncomputable section

open IsLocalRing PowerSeries WithConv

namespace TauCeti.FormalModule

open FormalGroup

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] {F G H : FormalGroup R}
  [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (ρ : FormalModule O F)

namespace TorsionAlgebra

/-- For `a ∣ b`, the quotient map `R⟦X⟧ ⧸ ([b]) → R⟦X⟧ ⧸ ([a])` as a homomorphism of Hopf algebras:
the inclusion `F[a] ⊆ F[b]` is a homomorphism of group schemes. -/
def factorBialgHom {a b : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] (h : a ∣ b) :
    ρ.TorsionAlgebra b →ₐc[R] ρ.TorsionAlgebra a :=
  FormalGroupHom.KernelAlgebra.bialgHom (factor ρ h) (FormalGroupHom.id F) (by simp)

@[simp]
theorem coe_factorBialgHom {a b : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] (h : a ∣ b) :
    (factorBialgHom ρ h : ρ.TorsionAlgebra b →ₐ[R] ρ.TorsionAlgebra a) = factor ρ h :=
  FormalGroupHom.KernelAlgebra.coe_bialgHom ..

@[simp]
theorem factorBialgHom_apply {a b : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] (h : a ∣ b)
    (x : ρ.TorsionAlgebra b) : factorBialgHom ρ h x = factor ρ h x :=
  FormalGroupHom.KernelAlgebra.bialgHom_apply ..

/-- The map `R⟦X⟧ ⧸ ([a]) → R⟦X⟧ ⧸ ([a b])`, `X ↦ [b](X)`, as a homomorphism of Hopf algebras:
multiplication by `b` is a homomorphism of group schemes `F[a b] → F[a]`. -/
def actMapBialgHom (a b : O) [(ρ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny] :
    ρ.TorsionAlgebra a →ₐc[R] ρ.TorsionAlgebra (a * b) :=
  FormalGroupHom.KernelAlgebra.bialgHom (actMap ρ a b) (ρ.act b) (by
    simp [subst_X (ρ.act b).hasSubst])

@[simp]
theorem coe_actMapBialgHom (a b : O) [(ρ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny] :
    (actMapBialgHom ρ a b : ρ.TorsionAlgebra a →ₐ[R] ρ.TorsionAlgebra (a * b)) = actMap ρ a b :=
  FormalGroupHom.KernelAlgebra.coe_bialgHom ..

@[simp]
theorem actMapBialgHom_apply (a b : O) [(ρ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny]
    (x : ρ.TorsionAlgebra a) : actMapBialgHom ρ a b x = actMap ρ a b x :=
  FormalGroupHom.KernelAlgebra.bialgHom_apply ..

end TorsionAlgebra

namespace Hom

variable {ρ} {τ : FormalModule O G} {υ : FormalModule O H}

/-- A homomorphism of formal modules `f : F → G` induces a homomorphism of Hopf algebras
`R⟦X⟧ ⧸ ([a]_G) → R⟦X⟧ ⧸ ([a]_F)`, `X ↦ f(X)`: its restriction `F[a] → G[a]` to `a`-torsion is a
homomorphism of group schemes. -/
def torsionBialgHom (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny] :
    τ.TorsionAlgebra a →ₐc[R] ρ.TorsionAlgebra a :=
  FormalGroupHom.KernelAlgebra.bialgHom (f.torsionAlgebraMap a) f.toFormalGroupHom (by
    simp [subst_X f.hasSubst])

@[simp]
theorem coe_torsionBialgHom (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny] :
    (f.torsionBialgHom a : τ.TorsionAlgebra a →ₐ[R] ρ.TorsionAlgebra a) = f.torsionAlgebraMap a :=
  FormalGroupHom.KernelAlgebra.coe_bialgHom ..

@[simp]
theorem torsionBialgHom_apply (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny]
    (x : τ.TorsionAlgebra a) : f.torsionBialgHom a x = f.torsionAlgebraMap a x :=
  FormalGroupHom.KernelAlgebra.bialgHom_apply ..

@[simp]
theorem torsionBialgHom_id (a : O) [(ρ.act a).IsIsogeny] :
    (Hom.id ρ).torsionBialgHom a = BialgHom.id R _ :=
  BialgHom.coe_toAlgHom_injective <| by simp

/-- The Hopf algebras of torsion are contravariantly functorial. -/
theorem torsionBialgHom_comp (g : τ.Hom υ) (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny]
    [(τ.act a).IsIsogeny] [(υ.act a).IsIsogeny] :
    (g.comp f).torsionBialgHom a = (f.torsionBialgHom a).comp (g.torsionBialgHom a) :=
  BialgHom.coe_toAlgHom_injective <| by simp [torsionAlgebraMap_comp]

end Hom

/-! ### The action of scalars on torsion -/

section Action

variable (a : O) [(ρ.act a).IsIsogeny]

/-- Scalars congruent modulo `a` act equally on the `a`-torsion. -/
theorem torsionBialgHom_actHom_eq_of_dvd_sub {b c : O} (h : a ∣ b - c) :
    (ρ.actHom b).torsionBialgHom a = (ρ.actHom c).torsionBialgHom a := by
  refine BialgHom.coe_toAlgHom_injective <| FormalGroupHom.KernelAlgebra.algHom_ext ?_
  obtain ⟨u, -, hu⟩ := ρ.exists_act_sub_act_eq_mul b c
  simp only [Hom.coe_torsionBialgHom, Hom.torsionAlgebraMap_mk, actHom_toFormalGroupHom,
    subst_X (ρ.act _).hasSubst]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, hu]
  exact (ρ.act_dvd_act_of_dvd h).mul_right u

/-- The action of `O ⧸ (a)` on the coordinate ring of the `a`-torsion of a formal module by
endomorphisms of Hopf algebras: the class of `b` acts by `X ↦ [b](X)`. -/
def torsionAction : O ⧸ Ideal.span {a} →* (ρ.TorsionAlgebra a →ₐc[R] ρ.TorsionAlgebra a) where
  toFun := Quotient.lift (fun b ↦ (ρ.actHom b).torsionBialgHom a) fun b c h ↦
    ρ.torsionBialgHom_actHom_eq_of_dvd_sub a <| Ideal.mem_span_singleton.mp <|
      (Submodule.quotientRel_def _).mp h
  -- The quotient lift takes the class of `b` to the map of `b` by definition.
  map_one' := by
    change (ρ.actHom 1).torsionBialgHom a = 1
    rw [actHom_one, Hom.torsionBialgHom_id]
    -- The unit of the monoid of endomorphisms is the identity.
    rfl
  map_mul' := by
    refine Ideal.Quotient.mk_surjective.forall₂.mpr fun b c ↦ ?_
    change (ρ.actHom (b * c)).torsionBialgHom a =
      (ρ.actHom b).torsionBialgHom a * (ρ.actHom c).torsionBialgHom a
    refine BialgHom.ext fun x ↦ ?_
    rw [mul_comm, actHom_mul, Hom.torsionBialgHom_comp, BialgHom.comp_apply, BialgHom.mul_apply]

@[simp]
theorem torsionAction_mk (b : O) :
    ρ.torsionAction a (Ideal.Quotient.mk _ b) = (ρ.actHom b).torsionBialgHom a := (rfl)

/-- The `a`-torsion is killed by `a`: the zero of `O ⧸ (a)`, which is the class of `a`, acts by the
trivial endomorphism. -/
@[simp]
theorem toConv_torsionAction_zero :
    letI := ρ.isComm
    toConv (ρ.torsionAction a 0) = 1 := by
  let _ := ρ.isComm
  refine BialgHom.convToAlgHom_injective ?_
  rw [map_one, BialgHom.convToAlgHom_apply, ofConv_toConv,
    ← (Ideal.Quotient.mk (Ideal.span {a})).map_zero, torsionAction_mk]
  refine WithConv.ext <| FormalGroupHom.KernelAlgebra.algHom_ext ?_
  simp

/-- The action of scalars on the `a`-torsion is additive for the group structure of the torsion: the
sum of two scalars acts by the convolution product of their actions. -/
theorem toConv_torsionAction_add (x y : O ⧸ Ideal.span {a}) :
    letI := ρ.isComm
    toConv (ρ.torsionAction a (x + y)) =
      toConv (ρ.torsionAction a x) * toConv (ρ.torsionAction a y) := by
  let _ := ρ.isComm
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- Compare the images of the tautological point, which are `[b + c](X)` and `[b](X) + [c](X)`.
  let P := FormalGroupHom.KernelAlgebra.point (ρ.act a)
  let e := FormalGroupHom.KernelAlgebra.pointMulEquiv (ρ.act a) (ρ.TorsionAlgebra a)
  have h (d : O) : (e (toConv ((ρ.actHom d).torsionBialgHom a : _ →ₐ[R] _))).toAdd.val =
      (ρ.act d).toAdicPointHom _ _ P := AdicPoint.ext <| by
    simp [e, P, subst_X (ρ.act d).hasSubst]
  have key : e (toConv ((ρ.actHom (b + c)).torsionBialgHom a : _ →ₐ[R] _)) =
      e (toConv ((ρ.actHom b).torsionBialgHom a : _ →ₐ[R] _)) *
        e (toConv ((ρ.actHom c).torsionBialgHom a : _ →ₐ[R] _)) := by
    refine Multiplicative.toAdd.injective <| Subtype.ext <| AdicPoint.ext ?_
    rw [toAdd_mul, AddSubgroup.coe_add, h, h, h, FormalGroupHom.val_toAdicPointHom,
      FormalGroupHom.val_toAdicPointHom_add_toAdicPointHom, ρ.act_add]
  rw [← map_mul] at key
  refine BialgHom.convToAlgHom_injective ?_
  rw [map_mul, ← map_add, torsionAction_mk, torsionAction_mk, torsionAction_mk]
  simpa only [BialgHom.convToAlgHom_apply, ofConv_toConv] using e.injective key

end Action

end TauCeti.FormalModule
