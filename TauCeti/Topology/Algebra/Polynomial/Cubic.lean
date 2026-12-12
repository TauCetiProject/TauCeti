/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The coefficient topology on cubics

A binary cubic has four ordered coefficients, including the leading coefficient even when it
vanishes. Giving `Cubic R` the product topology lets us transport continuity and density of
coefficient maps to the space of forms. In particular, reduction of p-adic cubics to a finite
residue ring is continuous and integral cubics are dense in the p-adic ones.
-/

public section

namespace Cubic

variable {R S : Type*}

/-- The topology of coefficientwise convergence in descending degree. -/
instance instTopologicalSpace [TopologicalSpace R] : TopologicalSpace (Cubic R) :=
  TopologicalSpace.induced (fun P ↦ (P.a, P.b, P.c, P.d)) inferInstance

/-- Read off all four coefficients as a homeomorphism with the product space. -/
def homeomorphProd (R : Type*) [TopologicalSpace R] : Cubic R ≃ₜ R × R × R × R where
  toFun P := (P.a, P.b, P.c, P.d)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

variable [TopologicalSpace R]

@[simp] theorem homeomorphProd_apply (P : Cubic R) :
    homeomorphProd R P = (P.a, P.b, P.c, P.d) := (rfl)

@[simp] theorem homeomorphProd_symm_apply (x : R × R × R × R) :
    (homeomorphProd R).symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ := (rfl)

instance instCompactSpace [CompactSpace R] : CompactSpace (Cubic R) :=
  (homeomorphProd R).symm.compactSpace

instance instDiscreteTopology [DiscreteTopology R] : DiscreteTopology (Cubic R) :=
  (homeomorphProd R).symm.discreteTopology

/-- Continuity of a family of cubics is equivalent to continuity of each coefficient. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Cubic R} :
    Continuous f ↔ Continuous (fun x ↦ (f x).a) ∧ Continuous (fun x ↦ (f x).b) ∧
      Continuous (fun x ↦ (f x).c) ∧ Continuous (fun x ↦ (f x).d) := by
  rw [← (homeomorphProd R).comp_continuous_iff]
  simp only [Function.comp_def, homeomorphProd_apply, continuous_prodMk]

@[fun_prop] theorem continuous_a : Continuous (a : Cubic R → R) :=
  (continuous_iff.mp (continuous_id (X := Cubic R))).1

@[fun_prop] theorem continuous_b : Continuous (b : Cubic R → R) :=
  (continuous_iff.mp (continuous_id (X := Cubic R))).2.1

@[fun_prop] theorem continuous_c : Continuous (c : Cubic R → R) :=
  (continuous_iff.mp (continuous_id (X := Cubic R))).2.2.1

@[fun_prop] theorem continuous_d : Continuous (d : Cubic R → R) :=
  (continuous_iff.mp (continuous_id (X := Cubic R))).2.2.2

variable [Semiring R] [Semiring S] [TopologicalSpace S] {φ : R →+* S}

/-- Applying a continuous coefficient homomorphism to cubics is continuous. -/
@[fun_prop]
theorem continuous_map (h : Continuous φ) : Continuous (Cubic.map φ) := by
  rw [continuous_iff]
  simp only [map_a, map_b, map_c, map_d]
  exact ⟨h.comp continuous_a, h.comp continuous_b, h.comp continuous_c, h.comp continuous_d⟩

omit [TopologicalSpace R] in
/-- A coefficient homomorphism with dense range gives a dense family of cubics. -/
theorem denseRange_map (h : DenseRange φ) : DenseRange (Cubic.map φ) := by
  have hd := h.prodMap (h.prodMap (h.prodMap h))
  let e := (homeomorphProd S).symm
  apply DenseRange.of_comp (g := fun x : R × R × R × R ↦
    (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Cubic R))
  simpa only [e, Function.comp_def, homeomorphProd_symm_apply, Prod.map, Cubic.map] using
    e.surjective.denseRange.comp hd e.continuous

end Cubic
