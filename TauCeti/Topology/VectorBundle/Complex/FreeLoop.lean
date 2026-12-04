/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Topology.VectorBundle.FiberCast

/-!
# The Chern transgression of loops of free loops

Let `E` be a complex vector bundle over a space `X`, with finite-dimensional model fibre `F`. A
loop `Λ` of free loops of `X` at a free loop `γ` sweeps out the torus `(s, t) ↦ Λ t (exp (2πis))`
(`TauCeti.freeLoopTorusCube`), whose class in `H₂(X; ℤ)` is the torus class of `Λ`
(`TauCeti.freeLoopTorusClassHom`). The **Chern transgression**
`TauCeti.freeLoopClutchingNumberHom F E γ` sends `Λ` to the first Chern number of `E` on this
torus, its torus clutching number (`TauCeti.torusClutchingNumber`). It is a homomorphism
`π₁(𝓛X, γ) → ℤ`, the free-loop counterpart of the clutching number homomorphism
`TauCeti.clutchingNumberHom` on `π₂(X, x)`:

* the torus clutching number is invariant under homotopies through maps of the torus
  (`TauCeti.torusClutchingNumber_eq_of_homotopy`), and a homotopy of loops of free loops relative
  to their ends sweeps out such a homotopy;
* the product of two loops of free loops sweeps out their two tori one after the other, along
  their common circle `γ`, and torus clutching numbers add up under this concatenation
  (`TauCeti.torusClutchingNumber_eq_add`).

The Chern transgression is the Chern counterpart of the torus class, and it has the same two
degenerate cases:

* at the constant loop at `x`, a loop of free loops all starting at `x` sweeps out a sphere based
  at `x` (`GenLoop.freeLoopTorus`), and its Chern transgression is the clutching number of `E` on
  that sphere (`TauCeti.freeLoopClutchingNumberHom_ofMul_mk_eq_clutchingNumber`), as its torus
  class is the Hurewicz class of the sphere
  (`TauCeti.cubicalFreeLoopTorusClassHom_eq_cubicalHurewicz`);
* a loop of constant loops sweeps out a torus that does not depend on the circle coordinate, and
  its Chern transgression vanishes
  (`TauCeti.freeLoopClutchingNumberHom_ofMul_mk_eq_zero_of_forall_const`): a frame along the
  circle of points it runs through, twisted by a path of automorphisms to close up, is a frame over
  the square that agrees across its vertical edges.

In the Floer theory of a symplectomorphism, a loop of seamed paths sweeps out a torus in the
mapping torus, and the Chern transgression of the vertical tangent bundle on these tori is, with
the area transgression, one of the two periods of loops of seamed paths.

## Main definitions

* `TauCeti.freeLoopClutchingNumberHom F E γ`: the Chern transgression `π₁(𝓛X, γ) → ℤ` of `E`.

## Main results

* `TauCeti.freeLoopClutchingNumberHom_ofMul_mk`: the Chern transgression of a loop of free loops
  is the torus clutching number of the torus it sweeps out.
* `TauCeti.freeLoopClutchingNumberHom_ofMul_mk_eq_clutchingNumber`: on loops of based loops it is
  the clutching number of the sphere they sweep out.
* `TauCeti.freeLoopClutchingNumberHom_ofMul_mk_eq_zero_of_forall_const`: it vanishes on loops of
  constant loops.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 (the first Chern class on tori swept
  out by loops of free loops).
-/

public section

noncomputable section

open Bundle Set
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

variable (F E) in
/-- **Homotopy invariance.** Homotopic loops of free loops sweep out tori with the same torus
clutching number. -/
private theorem torusClutchingNumber_freeLoopTorusCube_eq_of_homotopic {γ : C(Circle, X)}
    {Λ Λ' : Ω^ (Fin 1) C(Circle, X) γ} (h : GenLoop.Homotopic Λ Λ') :
    torusClutchingNumber F E (freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1)) =
      torusClutchingNumber F E (freeLoopTorusCube (Λ' : SingularCube C(Circle, X) 1)) := by
  obtain ⟨H⟩ := h
  -- The homotopy of tori swept out by the homotopy of loops.
  let K : C(I × (Fin 2 → I), X) := (freeLoopEval X).comp
    ⟨fun q ↦ (unitToCircle (q.2 0), H (q.1, fun _ ↦ q.2 1)), by fun_prop⟩
  have hK (r : I) (y : Fin 2 → I) : K (r, y) = H (r, fun _ ↦ y 1) (unitToCircle (y 0)) := by
    simp [K]
  have h0 : K.curry 0 = freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1) := by
    ext y
    simp [hK]
  have h1 : K.curry 1 = freeLoopTorusCube (Λ' : SingularCube C(Circle, X) 1) := by
    ext y
    simp [hK]
  rw [← h0, ← h1]
  refine torusClutchingNumber_eq_of_homotopy K (fun r t ↦ by simp [hK]) fun r s ↦ ?_
  -- The homotopy is relative to the boundary, where both loops are at `γ`.
  rw [hK, hK]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
  rw [H.eq_fst r ⟨0, Or.inr rfl⟩, H.eq_fst r ⟨0, Or.inl rfl⟩]
  simp only [GenLoop.coe_coe]
  rw [GenLoop.boundary Λ (fun _ ↦ 1) ⟨0, Or.inr rfl⟩,
    GenLoop.boundary Λ (fun _ ↦ 0) ⟨0, Or.inl rfl⟩]

variable (F E) in
/-- **Additivity.** The torus swept out by the concatenation `GenLoop.transAt 0 Λ' Λ` of two loops
of free loops at `γ`, `Λ'` followed by `Λ`, has torus clutching number the sum of those of the tori
swept out by `Λ'` and by `Λ`. -/
private theorem torusClutchingNumber_freeLoopTorusCube_transAt {γ : C(Circle, X)}
    (Λ Λ' : Ω^ (Fin 1) C(Circle, X) γ) :
    torusClutchingNumber F E
        (freeLoopTorusCube (GenLoop.transAt 0 Λ' Λ : SingularCube C(Circle, X) 1)) =
      torusClutchingNumber F E (freeLoopTorusCube (Λ' : SingularCube C(Circle, X) 1)) +
        torusClutchingNumber F E (freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1)) := by
  refine torusClutchingNumber_eq_add (freeLoopTorusCube_right_eq_left Λ')
    (freeLoopTorusCube_right_eq_left Λ)
    (fun s ↦ (freeLoopTorusCube_top Λ s).trans (freeLoopTorusCube_bottom Λ s).symm)
    (fun s ↦ (freeLoopTorusCube_bottom Λ s).trans (freeLoopTorusCube_bottom Λ' s).symm)
    (fun y hy ↦ ?_) fun y hy ↦ ?_
  · have h2 : 2 * (y 1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [unitInterval.nonneg (y 1)], by linarith⟩
    simp only [freeLoopTorusCube_apply, GenLoop.coe_coe, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rw [GenLoop.transAt_apply_of_le 0 Λ' Λ hy (a := projIcc 0 1 zero_le_one (2 * y 1))
      (by simp [projIcc_of_mem _ h2]), Function.update_eq_const_of_subsingleton,
      ← Function.const_def]
  · simp only [freeLoopTorusCube_apply, GenLoop.coe_coe, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rcases hy.lt_or_eq with hy | hy
    · have h2 : 2 * (y 1 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [unitInterval.le_one (y 1)]⟩
      rw [GenLoop.transAt_apply_of_lt 0 Λ' Λ hy (a := projIcc 0 1 zero_le_one (2 * y 1 - 1))
        (by simp [projIcc_of_mem _ h2]), Function.update_eq_const_of_subsingleton,
        ← Function.const_def]
    · -- At `t = 1/2` the concatenation is at the start of `Λ`, which is `γ`.
      have h0 : projIcc (0 : ℝ) 1 zero_le_one (2 * y 1 - 1) = 0 :=
        Subtype.ext (by rw [← hy, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]; norm_num)
      rw [GenLoop.transAt_apply_of_coe_eq_half 0 Λ' Λ hy.symm, h0,
        GenLoop.boundary Λ (fun _ ↦ 0) ⟨0, Or.inl rfl⟩]

variable (F E) in
/-- **The Chern transgression of loops of free loops**: the homomorphism `π₁(𝓛X, γ) → ℤ` sending a
loop `Λ` of free loops at `γ` to the first Chern number of `E` on the torus
`(s, t) ↦ Λ t (exp (2πis))` that it sweeps out, its torus clutching number. -/
def freeLoopClutchingNumberHom (γ : C(Circle, X)) :
    Additive (HomotopyGroup (Fin 1) C(Circle, X) γ) →+ ℤ :=
  AddMonoidHom.mk' (fun a ↦ Quotient.liftOn (Additive.toMul a : HomotopyGroup (Fin 1) _ γ)
    (fun Λ ↦ torusClutchingNumber F E (freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1)))
    fun _ _ h ↦ torusClutchingNumber_freeLoopTorusCube_eq_of_homotopic F E h) fun a b ↦ by
    obtain ⟨Λ, rfl⟩ : ∃ Λ, Additive.ofMul (α := HomotopyGroup (Fin 1) _ γ) ⟦Λ⟧ = a :=
      Quotient.exists_rep (Additive.toMul a : HomotopyGroup (Fin 1) _ γ)
    obtain ⟨Λ', rfl⟩ : ∃ Λ', Additive.ofMul (α := HomotopyGroup (Fin 1) _ γ) ⟦Λ'⟧ = b :=
      Quotient.exists_rep (Additive.toMul b : HomotopyGroup (Fin 1) _ γ)
    -- The sum of the classes of `Λ` and `Λ'` is the class of their concatenation.
    rw [← HomotopyGroup.ofMul_transAt 0 Λ' Λ]
    exact (torusClutchingNumber_freeLoopTorusCube_transAt F E Λ Λ').trans (add_comm _ _)

/-- The Chern transgression of a loop of free loops is the torus clutching number of the torus it
sweeps out. -/
@[simp]
theorem freeLoopClutchingNumberHom_ofMul_mk {γ : C(Circle, X)} (Λ : Ω^ (Fin 1) C(Circle, X) γ) :
    freeLoopClutchingNumberHom F E γ (Additive.ofMul ⟦Λ⟧) =
      torusClutchingNumber F E (freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1)) :=
  (rfl)

/-- **The Chern transgression of a loop of based loops is a clutching number of a sphere.** For a
loop `Λ` of free loops at the constant loop at `x` whose loops all start at `x`, the Chern
transgression of `Λ` is the clutching number of `E` on the sphere it sweeps out, read as an element
of `π₂(X, x)`. -/
theorem freeLoopClutchingNumberHom_ofMul_mk_eq_clutchingNumber {x : X}
    (Λ : Ω^ (Fin 1) C(Circle, X) (ContinuousMap.const Circle x)) (hΛ : ∀ t, Λ t 1 = x) :
    freeLoopClutchingNumberHom F E _ (Additive.ofMul ⟦Λ⟧) =
      clutchingNumber F E (GenLoop.freeLoopTorus Λ hΛ) := by
  have h : ((GenLoop.freeLoopTorus Λ hΛ : Ω^ (Fin 2) X x) : C(Fin 2 → I, X)) =
      freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1) := by
    ext y
    simp
  rw [freeLoopClutchingNumberHom_ofMul_mk, ← h]
  exact torusClutchingNumber_eq_clutchingNumber (GenLoop.freeLoopTorus Λ hΛ)

/-- **The Chern transgression of a loop of constant loops vanishes**: the torus swept out by a
loop of constant loops does not depend on the circle coordinate, and its torus clutching number is
`0`. -/
theorem freeLoopClutchingNumberHom_ofMul_mk_eq_zero_of_forall_const {γ : C(Circle, X)}
    (Λ : Ω^ (Fin 1) C(Circle, X) γ) (hΛ : ∀ t z, Λ t z = Λ t 1) :
    freeLoopClutchingNumberHom F E γ (Additive.ofMul ⟦Λ⟧) = 0 := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  set w := freeLoopTorusCube (Λ : SingularCube C(Circle, X) 1)
  -- The torus is the circle `c` of points of the constant loops, read on the second coordinate.
  let c : I → X := fun s ↦ Λ (fun _ ↦ s) 1
  have hc : Continuous c := by fun_prop
  have hwc (y : Fin 2 → I) : w y = c (y 1) := by
    simp only [w, freeLoopTorusCube_apply, GenLoop.coe_coe, c, hΛ]
  have hc₁₀ : c 1 = c 0 := by
    simp only [c, GenLoop.boundary Λ (fun _ ↦ 1) ⟨0, Or.inr rfl⟩,
      GenLoop.boundary Λ (fun _ ↦ 0) ⟨0, Or.inl rfl⟩]
  -- A frame `Φ` along `c`, and the automorphism `g` comparing its two ends.
  obtain ⟨Φ, hΦ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) hc
  obtain ⟨G, -, hG⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun _ : I ↦ c 0) (g := fun _ : I ↦ c 1) (fun _ ↦ hc₁₀.symm) (φ := fun _ ↦ Φ 0)
    (ψ := fun _ ↦ Φ 1) (hΦ.comp (continuous_const.prodMk continuous_snd))
    (hΦ.comp (continuous_const.prodMk continuous_snd))
  obtain ⟨P, hPc, hP0, hP1⟩ := ContinuousLinearEquiv.exists_continuous_path_refl (G 0)
  -- The frame `Φ ∘ P` over the square closes up across the top and bottom edges and does not
  -- depend on the first coordinate, so it agrees across the vertical edges.
  let Ψ : ∀ y, F ≃L[ℂ] E (w y) := fun y ↦
    ((P (y 1)).trans (Φ (y 1))).trans (fiberCast (hwc y).symm)
  have hΨ (y : Fin 2 → I) (v : F) :
      TotalSpace.mk' F (w y) (Ψ y v) = TotalSpace.mk' F (c (y 1)) (Φ (y 1) (P (y 1) v)) := by
    simp only [Ψ, ContinuousLinearEquiv.trans_apply, mk_fiberCast]
  have hΨc : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (w q.1) (Ψ q.1 q.2) := by
    simp only [hΨ]
    have hP : Continuous fun q : (Fin 2 → I) × F ↦ P (q.1 1) q.2 :=
      (hPc.comp ((continuous_apply 1).comp continuous_fst)).clm_apply continuous_snd
    exact hΦ.comp (((continuous_apply 1).comp continuous_fst).prodMk hP)
  have h := torusClutchingNumber_mul_two_pi_eq_of_frame hΨc (k := fun _ ↦ .refl ℂ F)
    (fun t v ↦ by
      rw [hΨ, hΨ, ContinuousLinearEquiv.refl_apply]
      exact congrArg (fun s ↦ TotalSpace.mk' F (c s) (Φ s (P s v))) (by simp))
    (fun s v ↦ ?_) continuous_const (θ := fun _ ↦ 0)
    fun _ ↦ by simp [ContinuousLinearEquiv.normalizedDet_refl]
  · simpa using h
  · rw [hΨ, hΨ]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hP1, hP0,
      ContinuousLinearEquiv.refl_apply]
    exact hG 0 v

end TauCeti
