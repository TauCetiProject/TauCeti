/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Centralizer.BaseChange
public import TauCeti.RingTheory.Isocrystal.PhiNGModule
import TauCeti.Algebra.Algebra.SMulDistribClass

/-!
# Endomorphisms and automorphisms of a `(φ, N, G)`-module over an algebra

Let `D` be a `(φ, N, G)`-module over the field `L`, where the Frobenius `σ` of `L` and `G` fix the
ring `F`. For a commutative `F`-algebra `R`, the operators of `D` (the scalars from `L`, the
Frobenius, the monodromy and the elements of `G`) extend `R`-linearly to `R ⊗[F] D`. This file
proves that the endomorphisms of `R ⊗[F] D` that commute with these extensions are
`R ⊗[F] End(D)`, if `D` is finite-dimensional and `R` is free over `F`, for example if `F` is a
field. So the group of automorphisms over `R` is the group of units of `R ⊗[F] End(D)`.

## Main definitions

* `TauCeti.PhiNGModule.operators M`: the operators of `D`, as `F`-linear maps.
* `TauCeti.PhiNGModule.endSubalgebraEquivCentralizer M`: `End(D)` is their centralizer.
* `TauCeti.PhiNGModule.endSubalgebraBaseChangeEquiv R M`: the isomorphism from `R ⊗[F] End(D)` to
  the endomorphisms of `R ⊗[F] D` that commute with the operators.
* `TauCeti.PhiNGModule.autBaseChangeEquiv R M`: the same for the groups of units.

## References

* L. A. Betts, J. Stix, *Galois sections and p-adic period mappings*, Definition 2.13.
-/

public section

open TensorProduct

namespace TauCeti.PhiNGModule

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L} {c : L} {G : Type*}
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G F L] {D : Type*} [AddCommGroup D] [Module L D]
  [DistribMulAction G D] [SMulDistribClass G L D] [Module F D] [IsScalarTower F L D]
  (M : PhiNGModule σ c G D)

/-- The operators of a `(φ, N, G)`-module as `F`-linear maps: the scalars from `L`, the Frobenius,
the monodromy and the elements of `G`. -/
def operators : Set (Module.End F D) :=
  {T | (∃ a : L, ∀ x, T x = a • x) ∨ (∀ x, T x = M.frobenius x) ∨ (∀ x, T x = M.monodromy x) ∨
    ∃ g : G, ∀ x, T x = g • x}

omit [SMulCommClass G F L] [IsScalarTower F L D] in
theorem mem_operators_iff {T : Module.End F D} :
    T ∈ M.operators ↔ (∃ a : L, ∀ x, T x = a • x) ∨ (∀ x, T x = M.frobenius x) ∨
      (∀ x, T x = M.monodromy x) ∨ ∃ g : G, ∀ x, T x = g • x :=
  Iff.rfl

/-- An `F`-linear map commutes with the operators exactly when it is `L`-linear and commutes with
the Frobenius, the monodromy and the action of `G`. -/
theorem mem_centralizer_operators_iff {f : Module.End F D} :
    f ∈ Subalgebra.centralizer F M.operators ↔ (∀ (a : L) x, f (a • x) = a • f x) ∧
      (∀ x, f (M.frobenius x) = M.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    have key {T : Module.End F D} (hT : T ∈ M.operators) (x : D) : f (T x) = T (f x) :=
      (LinearMap.congr_fun (h T hT) x).symm
    have := MulSemiringAction.smulCommClass_of_smulDistribClass F L G D
    have hφ (r : F) (x : D) : M.frobenius (r • x) = r • M.frobenius x := by
      rw [← algebraMap_smul L r x, M.frobenius.map_smulₛₗ, ← algebraMap_smul L r (M.frobenius x)]
      simp
    exact ⟨fun a ↦ key (T := Algebra.lsmul F F D a) (.inl ⟨a, fun _ ↦ rfl⟩),
      key (T := { M.frobenius with map_smul' := hφ }) (.inr (.inl fun _ ↦ rfl)),
      key (T := M.monodromy.restrictScalars F) (.inr (.inr (.inl fun _ ↦ rfl))),
      fun g ↦ key (T := DistribSMul.toLinearMap F D g) (.inr (.inr (.inr ⟨g, fun _ ↦ rfl⟩)))⟩
  · rintro ⟨hL, hφ, hN, hG⟩ T hT
    ext x
    obtain ⟨a, h⟩ | h | h | ⟨g, h⟩ := M.mem_operators_iff.1 hT <;> simp [h, hL, hφ, hN, hG]

/-- The endomorphism algebra of a `(φ, N, G)`-module is the centralizer of its operators. -/
def endSubalgebraEquivCentralizer :
    M.endSubalgebra ≃ₐ[F] Subalgebra.centralizer F M.operators where
  toFun f := ⟨f.val.restrictScalars F, M.mem_centralizer_operators_iff.2
    ⟨f.val.map_smul, mem_endSubalgebra_iff.1 f.property⟩⟩
  invFun f :=
    ⟨{ f.val with map_smul' := (M.mem_centralizer_operators_iff.1 f.property).1 },
      mem_endSubalgebra_iff.2 (M.mem_centralizer_operators_iff.1 f.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_endSubalgebraEquivCentralizer (f : M.endSubalgebra) :
    (M.endSubalgebraEquivCentralizer f : Module.End F D) = f.val.restrictScalars F :=
  (rfl)

variable (R : Type*) [CommRing R] [Algebra F R] [Module.Free F R] [Module.Finite L D]

/-- **Endomorphisms over an algebra.** If `D` is finite-dimensional over `L` and `R` is free over
`F`, then `r ⊗ f ↦ r • (1 ⊗ f)` identifies `R ⊗[F] End(D)` with the algebra of the `R`-linear
endomorphisms of `R ⊗[F] D` that commute with the scalars from `L`, the Frobenius, the monodromy and
the action of `G`. -/
noncomputable def endSubalgebraBaseChangeEquiv :
    R ⊗[F] M.endSubalgebra ≃ₐ[R]
      Subalgebra.centralizer R (LinearMap.baseChange R '' M.operators) :=
  (Algebra.TensorProduct.congr .refl M.endSubalgebraEquivCentralizer).trans
    (Subalgebra.centralizerBaseChangeEquiv
      (Finset.finite_toSet (Module.Finite.fg_top (R := L) (M := D)).choose) fun P hP hS ↦ by
        let Q : Submodule L D :=
          { P with
            smul_mem' := fun a x hx ↦ hS (Algebra.lsmul F F D a) (.inl ⟨a, fun _ ↦ rfl⟩) x hx }
        have hQ : Q = ⊤ := top_unique <|
          (Module.Finite.fg_top (R := L) (M := D)).choose_spec.ge.trans (Submodule.span_le.2 hP)
        exact Submodule.eq_top_iff'.2 fun x ↦ (hQ ▸ Submodule.mem_top : x ∈ Q))

@[simp]
theorem coe_endSubalgebraBaseChangeEquiv_tmul (r : R) (f : M.endSubalgebra) :
    (M.endSubalgebraBaseChangeEquiv R (r ⊗ₜ f) : Module.End R (R ⊗[F] D)) =
      r • (f.val.restrictScalars F).baseChange R := by
  simp [endSubalgebraBaseChangeEquiv]

/-- **Automorphisms over an algebra.** The units of `R ⊗[F] End(D)` are the `R`-linear automorphisms
of `R ⊗[F] D` that commute with the operators of `D`. -/
noncomputable def autBaseChangeEquiv :
    (R ⊗[F] M.endSubalgebra)ˣ ≃*
      (Subalgebra.centralizer R (LinearMap.baseChange R '' M.operators))ˣ :=
  Units.mapEquiv (M.endSubalgebraBaseChangeEquiv R).toMulEquiv

@[simp]
theorem val_autBaseChangeEquiv (u : (R ⊗[F] M.endSubalgebra)ˣ) :
    (M.autBaseChangeEquiv R u).val = M.endSubalgebraBaseChangeEquiv R u.val :=
  (rfl)

end TauCeti.PhiNGModule
