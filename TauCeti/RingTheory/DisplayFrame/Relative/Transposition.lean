/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DisplayFrame.Relative.Dual

/-!
# Transposition of homomorphisms of windows

Over an `O`-frame, transposition makes window duality contravariant and `O`-linear.
The frame Frobenius fixes the image of `O` in `S`, so scalar multiples by elements of
`O` commute with divided Frobenius even though arbitrary `S`-multiples need not.

`TauCeti.RelativeDisplayFrame.Window.Hom.dualEquiv` identifies the module of homomorphisms
with the module of homomorphisms between the dual windows in reverse order. Evaluation is
natural and satisfies the duality triangle. In particular, a map to the dual window can
be compared with its transpose on the original window, as required for polarizations.

For the relative duality convention see A. Mihatsch, *Relative unitary RZ-spaces and the
arithmetic fundamental lemma*, §11.1, especially Definition 11.6.
-/

public section

open Module Submodule

namespace TauCeti.RelativeDisplayFrame.Window.Hom

variable {O : Type*} [CommRing O] {π : O} {q : ℕ} {S : Type*} [CommRing S] [Algebra O S]
  {I : Ideal S} {F : RelativeDisplayFrame π q I}
  {P P' P'' : Type*} [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module S P']
  [AddCommGroup P''] [Module S P'']
  {W : F.Window P} {W' : F.Window P'} {W'' : F.Window P''}

/-- The transpose of a window homomorphism acts by precomposition on linear forms. -/
noncomputable def dual (f : Hom W W') : Hom W'.dual W.dual where
  toLinearMap := f.toLinearMap.dualMap
  map_mem' φ hφ := by
    rw [dual_submodule, mem_dualFiltration] at hφ ⊢
    exact fun x hx ↦ hφ _ (f.map_mem hx)
  map_divFrobenius' φ := W.linearMap_ext_divFrobenius fun x ↦ by
    simp [dual_divFrobenius, dualDivFrobenius_apply_divFrobenius, ← f.map_divFrobenius]

@[simp] theorem dual_toLinearMap (f : Hom W W') :
    f.dual.toLinearMap = f.toLinearMap.dualMap := (rfl)

@[simp] theorem dual_apply (f : Hom W W') (φ : Dual S P') (x : P) :
    f.dual φ x = φ (f x) := (rfl)

@[simp] theorem dual_id (W : F.Window P) : (Hom.id W).dual = Hom.id W.dual := by
  ext
  simp

@[simp] theorem dual_comp (g : Hom W' W'') (f : Hom W W') :
    (g.comp f).dual = f.dual.comp g.dual := by
  ext
  simp

/-- Evaluation is natural in the window. -/
@[simp] theorem dual_dual_comp_toDualDual (f : Hom W W') :
    f.dual.dual.comp W.toDualDual = W'.toDualDual.comp f := by
  ext
  simp

/-- The inverse of evaluation is natural in the window. -/
@[simp] theorem ofDualDual_comp_dual_dual (f : Hom W W') :
    W'.ofDualDual.comp f.dual.dual = f.comp W.ofDualDual := by
  calc
    _ = W'.ofDualDual.comp ((f.dual.dual.comp W.toDualDual).comp W.ofDualDual) := by
      rw [comp_assoc, toDualDual_comp_ofDualDual, comp_id]
    _ = _ := by rw [dual_dual_comp_toDualDual, ← comp_assoc, ← comp_assoc,
      ofDualDual_comp_toDualDual, id_comp]

/-- The triangle identity for window duality. -/
@[simp] theorem dual_toDualDual_comp_toDualDual (W : F.Window P) :
    W.toDualDual.dual.comp W.dual.toDualDual = Hom.id W.dual := by
  ext
  simp

/-- Transposition is an `O`-linear equivalence on homomorphisms of windows. Its inverse
transposes again and transports along evaluation at the two ends. -/
noncomputable def dualEquiv (W : F.Window P) (W' : F.Window P') :
    Hom W W' ≃ₗ[O] Hom W'.dual W.dual where
  toFun := dual
  invFun g := W'.ofDualDual.comp (g.dual.comp W.toDualDual)
  left_inv f := by
    simp only [dual_dual_comp_toDualDual, ← comp_assoc, ofDualDual_comp_toDualDual, id_comp]
  right_inv g := by
    ext
    simp
  map_add' f g := by
    ext
    simp
  map_smul' a f := by
    ext
    simp [Algebra.smul_def]

@[simp] theorem dualEquiv_apply (f : Hom W W') : dualEquiv W W' f = f.dual := (rfl)

@[simp] theorem dualEquiv_symm_apply (g : Hom W'.dual W.dual) :
    (dualEquiv W W').symm g = W'.ofDualDual.comp (g.dual.comp W.toDualDual) := (rfl)

@[simp] theorem dual_zero : (0 : Hom W W').dual = 0 :=
  map_zero (dualEquiv W W')

@[simp] theorem dual_add (f g : Hom W W') : (f + g).dual = f.dual + g.dual :=
  map_add (dualEquiv W W') f g

@[simp] theorem dual_neg (f : Hom W W') : (-f).dual = -f.dual :=
  map_neg (dualEquiv W W') f

@[simp] theorem dual_sub (f g : Hom W W') : (f - g).dual = f.dual - g.dual :=
  map_sub (dualEquiv W W') f g

@[simp] theorem dual_smul (a : O) (f : Hom W W') : (a • f).dual = a • f.dual :=
  map_smul (dualEquiv W W') a f

end TauCeti.RelativeDisplayFrame.Window.Hom
