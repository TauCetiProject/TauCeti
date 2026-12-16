/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Bijectivity at points for families of locally constant functions

On a compact space `X`, an additive map `ψ` out of finite families of locally constant functions
is bijective as soon as it is bijective on values at each point and its zero sets at points are
open and detect `0` (`LocallyConstant.bijective_of_forall_bijective`).
-/

public section

open DirectSum

namespace LocallyConstant

/-- Let `ψ` take families of locally constant functions on a compact space `X` to `Y`, and
`res P : Y →+ T P` be restrictions to the points, such that `res P ∘ ψ` is a bijection `E P` of
the values at `P`. If the zero set of `res · y` is open for every `y` and is all of `X` only for
`y = 0`, then `ψ` is bijective. -/
theorem bijective_of_forall_bijective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {Λ : Type*} [AddCommGroup Λ] {I : Type*} {Y : Type*} [AddCommGroup Y] {T : X → Type*}
    [∀ P, AddCommGroup (T P)] (ψ : (⨁ _ : I, LocallyConstant X Λ) →+ Y) (res : ∀ P, Y →+ T P)
    (E : ∀ P, (⨁ _ : I, Λ) →+ T P) (hE : ∀ P, Function.Bijective (E P))
    (hres : ∀ m P, res P (ψ m) = E P (DirectSum.map (fun _ ↦
      FunLike.evalAddMonoidHom (LocallyConstant X Λ) P) m))
    (h_open : ∀ y, IsOpen {P | res P y = 0}) (h_zero : ∀ y, (∀ P, res P y = 0) → y = 0) :
    Function.Bijective ψ := by
  classical
  refine ⟨fun m m' h ↦ DFinsupp.ext fun i ↦ ext fun P ↦ ?_, fun y ↦ ?_⟩
  · have := (hE P).1 (((hres m P).symm.trans (congrArg (res P) h)).trans (hres m' P))
    simpa only [FunLike.evalAddMonoidHom_apply] using (DirectSum.map_apply _ i m).symm.trans
      ((DFunLike.congr_fun this i).trans (DirectSum.map_apply _ i m'))
  -- `coef P` are the coefficients of `y` at `P`; they are locally constant in `P`.
  let coef (P : X) : ⨁ _ : I, Λ := (Equiv.ofBijective _ (hE P)).symm (res P y)
  let ev (P : X) := DirectSum.map (fun (_ : I) ↦ FunLike.evalAddMonoidHom (LocallyConstant X Λ) P)
  have key (m) (Q : X) : res Q (y - ψ m) = 0 ↔ coef Q = ev Q m := by
    rw [map_sub, hres, sub_eq_zero, ← (hE Q).1.eq_iff]
    exact Iff.of_eq (congrArg (· = _) (Equiv.ofBijective_apply_symm_apply _ (hE Q) _).symm)
  let const := DirectSum.map fun (_ : I) ↦ constAddMonoidHom (X := X) (Y := Λ)
  have ev_const (a) (Q : X) : ev Q (const a) = a := DFinsupp.ext fun i ↦ by simp [ev, const]
  have hloc : IsLocallyConstant coef := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun P ↦ ?_
    filter_upwards [(h_open _).mem_nhds ((key (const (coef P)) P).mpr (ev_const _ _).symm)]
      with Q hQ
    exact ((key _ Q).mp hQ).trans (ev_const _ _)
  -- Finitely many values, hence finitely many indices with a non-zero coefficient.
  let t : Finset I := hloc.range_finite.toFinset.sup DFinsupp.support
  have h0 (i : I) (hi : i ∉ t) (P : X) : coef P i = 0 := by
    by_contra h
    exact hi (Finset.mem_sup.mpr
      ⟨coef P, hloc.range_finite.mem_toFinset.mpr ⟨P, rfl⟩, DFinsupp.mem_support_iff.mpr h⟩)
  let m : ⨁ _ : I, LocallyConstant X Λ :=
    DFinsupp.mk t fun i ↦ ⟨fun P ↦ coef P i, hloc.comp fun w ↦ w i⟩
  have hm (P : X) : coef P = ev P m := DFinsupp.ext fun i ↦ by
    by_cases hi : i ∈ t <;> simp [ev, m, DFinsupp.mk_apply, hi, h0]
  exact ⟨m, (sub_eq_zero.mp (h_zero _ fun P ↦ (key m P).mpr (hm P))).symm⟩

end LocallyConstant
