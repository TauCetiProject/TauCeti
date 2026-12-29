/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Centralizer.BaseChange
public import TauCeti.RingTheory.Isocrystal.PhiNGModule
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Endomorphisms and automorphisms of a `(φ, N, G)`-module over an algebra

Let `D` be a `(φ, N, G)`-module over the field `L`, where the Frobenius `σ` of `L` and `G` fix the
ring `F`. For a commutative `F`-algebra `R`, the operators of `D` (the scalars from `L`, the
Frobenius, the monodromy and the elements of `G`) extend `R`-linearly to `R ⊗[F] D`. This file
proves that the endomorphisms of `R ⊗[F] D` that commute with these extensions are
`R ⊗[F] End(D)`, if `D` is finite-dimensional and `R` is free over `F`, for example if `F` is a
field. So the group of automorphisms over `R` is the group of units of `R ⊗[F] End(D)`.

## Main definitions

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

variable (R : Type*) [CommRing R] [Algebra F R]

omit [SMulCommClass G F L] in
/-- An `R`-linear endomorphism of `R ⊗[F] D` commutes with the base changes of the operators of `D`
exactly when it commutes with those of the scalars from `L`, the Frobenius, the monodromy and the
elements of `G`. -/
theorem mem_centralizer_baseChange_operators_iff [SMulCommClass G F D]
    {T : Module.End R (R ⊗[F] D)} :
    T ∈ Subalgebra.centralizer R (LinearMap.baseChange R '' M.operators) ↔
      (∀ a : L, Commute T ((Algebra.lsmul F F D a).baseChange R)) ∧
      Commute T
        ((M.frobenius.restrictScalarsₛₗ (τ := RingHom.id F) (by simp)).baseChange R) ∧
      Commute T ((M.monodromy.restrictScalars F).baseChange R) ∧
      ∀ g : G, Commute T ((DistribSMul.toLinearMap F D g).baseChange R) := by
  rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_image]
  constructor
  · intro h
    exact ⟨fun a ↦ (h (M.mem_operators_iff.2 (.inl ⟨a, fun _ ↦ rfl⟩))).symm,
      (h (M.mem_operators_iff.2 (.inr (.inl fun _ ↦ by simp)))).symm,
      (h (M.mem_operators_iff.2 (.inr (.inr (.inl fun _ ↦ rfl))))).symm,
      fun g ↦ (h (M.mem_operators_iff.2 (.inr (.inr (.inr ⟨g, fun _ ↦ rfl⟩))))).symm⟩
  · rintro ⟨hL, hφ, hN, hG⟩ X hX
    obtain ⟨a, h⟩ | h | h | ⟨g, h⟩ := M.mem_operators_iff.1 hX
    · obtain rfl : X = Algebra.lsmul F F D a := LinearMap.ext h
      exact (hL a).symm
    · obtain rfl : X = M.frobenius.restrictScalarsₛₗ (τ := RingHom.id F) (by simp) :=
        LinearMap.ext fun x ↦ (h x).trans (by simp)
      exact hφ.symm
    · obtain rfl : X = M.monodromy.restrictScalars F := LinearMap.ext h
      exact hN.symm
    · obtain rfl : X = DistribSMul.toLinearMap F D g := LinearMap.ext h
      exact (hG g).symm

variable [Module.Free F R] [Module.Finite L D]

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
            smul_mem' := fun a x hx ↦
              hS (Algebra.lsmul F F D a) (M.mem_operators_iff.2 (.inl ⟨a, fun _ ↦ rfl⟩)) x hx }
        have hQ : Q = ⊤ := top_unique <|
          (Module.Finite.fg_top (R := L) (M := D)).choose_spec.ge.trans (Submodule.span_le.2 hP)
        exact Submodule.eq_top_iff'.2 fun x ↦ (hQ ▸ Submodule.mem_top : x ∈ Q))

@[simp]
theorem coe_endSubalgebraBaseChangeEquiv_tmul (r : R) (f : M.endSubalgebra) :
    (M.endSubalgebraBaseChangeEquiv R (r ⊗ₜ f) : Module.End R (R ⊗[F] D)) =
      r • (f.val.restrictScalars F).baseChange R := by
  simp [endSubalgebraBaseChangeEquiv]

@[simp]
theorem endSubalgebraBaseChangeEquiv_symm_baseChange (f : M.endSubalgebra)
    (hf : (f.val.restrictScalars F).baseChange R ∈
      Subalgebra.centralizer R (LinearMap.baseChange R '' M.operators)) :
    (M.endSubalgebraBaseChangeEquiv R).symm ⟨(f.val.restrictScalars F).baseChange R, hf⟩ =
      1 ⊗ₜ f :=
  (M.endSubalgebraBaseChangeEquiv R).symm_apply_eq.2 (Subtype.ext (by simp))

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

@[simp]
theorem val_autBaseChangeEquiv_symm
    (u : (Subalgebra.centralizer R (LinearMap.baseChange R '' M.operators))ˣ) :
    ((M.autBaseChangeEquiv R).symm u).val = (M.endSubalgebraBaseChangeEquiv R).symm u.val :=
  (rfl)

end TauCeti.PhiNGModule
