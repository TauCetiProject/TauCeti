/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.LinearSystem
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Smooth functions on a product and the stationary quotient

For parameters in a real normed space and finitely many equation coordinates,
the Koszul differential resolves restriction to the zero slice. The homotopy
is linear over functions pulled back from the parameter space.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.koszulComplex.Smooth.Product

variable (Y ι : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "E" => Y × (ι → ℝ)

/-- The equations on the second factor of the coordinate product. -/
def form (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ Y (ι → ℝ))

@[simp] theorem form_apply (i : ι) (x : E) : form Y ι i x = x.2 i :=
  (rfl)

/-- The constant directions on the second factor dual to the equations. -/
def axis (i : ι) : E := by
  classical
  exact (0, Pi.single i 1)

theorem form_axis (i : ι) : form Y ι i (axis Y ι i) = 1 := by
  classical
  simp [axis]

theorem form_axis_ne (i j : ι) (h : j ≠ i) : form Y ι j (axis Y ι i) = 0 := by
  classical
  simp [axis, h]

variable [Fintype ι]

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯
local notation "B" => C^∞⟮𝓘(ℝ, Y), Y; ℝ⟯

/-- The smooth Koszul differential on a product is exact in every positive degree. -/
theorem exactAt_succ (n : ℕ) : (koszulComplex (equations (form Y ι))).ExactAt (n + 1) :=
  Smooth.exactAt_succ _ _ (form_axis Y ι) (form_axis_ne Y ι) n

private def zeroSection : C^∞⟮𝓘(ℝ, Y), Y; 𝓘(ℝ, E), E⟯ :=
  ⟨fun y ↦ (y, 0), (contDiff_id.prodMk contDiff_const).contMDiff⟩

private def parameters : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, Y), Y⟯ :=
  ⟨Prod.fst, contDiff_fst.contMDiff⟩

/-- Restriction to the zero section of the equation coordinates. -/
def evaluate : A →ₐ[ℝ] B :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (zeroSection Y ι)

@[simp] theorem evaluate_apply (f : A) (y : Y) : evaluate Y ι f y = f (y, 0) := by
  rw [evaluate, ContMDiffMap.compRightAlgHom_apply]
  rfl

/-- Extension constant in the equation coordinates. -/
def extend : B →ₐ[ℝ] A :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (parameters Y ι)

@[simp] theorem extend_apply (g : B) (x : E) : extend Y ι g x = g x.1 := by
  rw [extend, ContMDiffMap.compRightAlgHom_apply]
  rfl

@[simp] theorem evaluate_extend (g : B) : evaluate Y ι (extend Y ι g) = g := by
  ext y
  simp

theorem range_eq_ker :
    LinearMap.range (equations (form Y ι)) = RingHom.ker (evaluate Y ι).toRingHom := by
  ext f
  rw [mem_range_iff _ _ (form_axis Y ι) (form_axis_ne Y ι), RingHom.mem_ker]
  change _ ↔ evaluate Y ι f = 0
  constructor
  · intro hf
    ext y
    rw [evaluate_apply]
    exact hf (y, 0) (fun _ ↦ by simp)
  · intro hf x hx
    have he : x.2 = 0 := funext fun i ↦ (form_apply Y ι i x).symm.trans (hx i)
    have hy := congrArg (fun g : B ↦ g x.1) hf
    rw [evaluate_apply, ← he] at hy
    exact hy

theorem evaluate_surjective : Function.Surjective (evaluate Y ι) :=
  fun g ↦ ⟨_, evaluate_extend Y ι g⟩

/-- The stationary quotient is the algebra of smooth functions of the parameters. -/
def quotientEquiv : (A ⧸ LinearMap.range (equations (form Y ι))) ≃ₐ[ℝ] B :=
  (Ideal.quotientEquivAlgOfEq ℝ (range_eq_ker Y ι)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (evaluate_surjective Y ι))

@[simp] theorem quotientEquiv_mk (f : A) :
    quotientEquiv Y ι (Ideal.Quotient.mk _ f) = evaluate Y ι f := by
  rw [quotientEquiv]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (evaluate_surjective Y ι) f

local notation "D" =>
  division (form Y ι) (axis Y ι) (form_axis Y ι) (form_axis_ne Y ι)

/-- Every substitution leaves functions of the parameters alone. Applying
`CoordinateDivision.linearHomotopy` with the extension morphism therefore gives a
homotopy over the parameter ring. -/
theorem subst_extend (i : ι) (g : B) : (D i).subst (extend Y ι g) = extend Y ι g := by
  ext x
  rw [division_subst, restrict_apply, extend_apply, extend_apply]
  simp [axis]

/-- The successive substitutions give evaluation at zero followed by extension. -/
theorem restrictList_eq (l : List ι) (hl : ∀ i, i ∈ l) (f : A) :
    CoordinateDivision.restrictList D l f = extend Y ι (evaluate Y ι f) := by
  have h : f - extend Y ι (evaluate Y ι f) ∈ LinearMap.range (equations (form Y ι)) := by
    rw [range_eq_ker, RingHom.mem_ker]
    change evaluate Y ι _ = 0
    rw [map_sub, evaluate_extend, sub_self]
  have hfix (g : B) (s : List ι) : CoordinateDivision.restrictList D s (extend Y ι g) =
      extend Y ι g := by
    induction s with
    | nil => rw [CoordinateDivision.restrictList_nil]
    | cons i s ih => rw [CoordinateDivision.restrictList_cons, subst_extend, ih]
  rw [CoordinateDivision.range_eq_ker_restrictList D l hl, RingHom.mem_ker, map_sub,
    sub_eq_zero, hfix] at h
  exact h

end TauCeti.koszulComplex.Smooth.Product
