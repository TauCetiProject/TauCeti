/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Spanning by polynomial evaluation vectors

For finitely many polynomials, their value vectors on a box with infinite sides span the
coordinate space exactly when the polynomials are linearly independent. One can remove the
zero locus of any nonzero polynomial without changing this criterion. In particular, for a
polynomial basis the evaluations determine every linear map out of the coordinate space.

If each point of a finite set `X` is separated from the others by a polynomial of a subspace `V`,
then evaluation at `X` maps `V` onto `K^X`, so its image has dimension `#X`.
-/

public section

namespace MvPolynomial

open Set

/-- On a box with infinite sides, even after removing the zeros of a nonzero polynomial `g`,
the value vectors of a finite family of polynomials span if and only if the family is linearly
independent. The variable type `σ` need not be finite. -/
theorem span_range_eval_eq_top_iff {K σ ι : Type*} [Field K] [Finite ι]
    (p : ι → MvPolynomial σ K) {s : σ → Set K} (hs : ∀ i, (s i).Infinite)
    {g : MvPolynomial σ K} (hg : g ≠ 0) :
    Submodule.span K (Set.range fun x : {x ∈ pi univ s | eval x g ≠ 0} ↦
      fun i ↦ eval x.val (p i)) = ⊤ ↔ LinearIndependent K p := by
  let A := {x ∈ pi univ s | eval x g ≠ 0}
  let E : MvPolynomial σ K →ₗ[K] (A → K) :=
    LinearMap.pi fun x ↦ (aeval x.val).toLinearMap
  have hE : Function.Injective E := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun f hf ↦ ?_)
    have hf' : E f = 0 := LinearMap.mem_ker.mp hf
    -- Multiplication by `g` fills in the points omitted from the box.
    have hfg : f * g = 0 := funext_set s hs fun x hx ↦ by
      rw [map_mul, map_zero]
      by_cases hxg : eval x g = 0
      · simp [hxg]
      · have hfx : eval x f = 0 := by
          simpa only [E, LinearMap.pi_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, Pi.zero_apply]
            using congrFun hf' (⟨x, hx, hxg⟩ : A)
        simp [hfx]
    exact (Submodule.mem_bot K).mpr ((mul_eq_zero.mp hfg).resolve_right hg)
  exact span_flip_eq_top_iff_linearIndependent.trans
    ⟨fun hp ↦ hp.of_comp E, fun hp ↦ hp.map' E (LinearMap.ker_eq_bot.mpr hE)⟩

section Separating

variable {K σ : Type*} [Field K] {V : Submodule K (MvPolynomial σ K)} {X : Finset (σ → K)}

/-- If each point `x` of a finite set `X` has a polynomial in `V` that is nonzero at `x` and zero
at the other points of `X`, then evaluation at `X` maps `V` onto `K^X`. -/
theorem map_pi_aeval_eq_top
    (hX : ∀ x ∈ X, ∃ F ∈ V, eval x F ≠ 0 ∧ ∀ y ∈ X, y ≠ x → eval y F = 0) :
    V.map (LinearMap.pi fun x : X ↦ (aeval (x : σ → K)).toLinearMap) = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun K X).span_eq, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨F, hF, hFx, hFy⟩ := hX x x.property
  refine ⟨(eval (x : σ → K) F)⁻¹ • F, Submodule.smul_mem _ _ hF, ?_⟩
  ext y
  rcases eq_or_ne y x with rfl | hyx
  · simp [hFx]
  · simp [hyx, hFy y y.property (Subtype.coe_ne_coe.mpr hyx)]

/-- If each point `x` of a finite set `X` has a polynomial in `V` that is nonzero at `x` and zero
at the other points of `X`, then the image of `V` under evaluation at `X` has dimension `#X`. -/
theorem finrank_map_pi_aeval_eq_card
    (hX : ∀ x ∈ X, ∃ F ∈ V, eval x F ≠ 0 ∧ ∀ y ∈ X, y ≠ x → eval y F = 0) :
    Module.finrank K (V.map (LinearMap.pi fun x : X ↦ (aeval (x : σ → K)).toLinearMap)) =
      X.card := by
  rw [map_pi_aeval_eq_top hX, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Separating

end MvPolynomial
