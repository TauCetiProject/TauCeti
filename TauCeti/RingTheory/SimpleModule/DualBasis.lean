/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# The dual basis lemma over a semisimple subalgebra

Let `A` be a subalgebra of a finite-dimensional algebra `B` over a field `K`. Through right
multiplication, `B` is a right `A`-module. When `A` is a semisimple ring this module is projective,
and it is finitely generated (a `K`-basis of `B` generates it), so it has a finite dual basis:
finitely many `bᵢ : B` and right `A`-linear coordinates `φᵢ : B → A` with `z = ∑ᵢ bᵢ φᵢ(z)` for
every `z : B`. This specializes the dual basis lemma for finite projective modules,
`TauCeti.exists_sum_dual_smul_eq`, to the right `A`-module `B`.

## Main results

* `Subalgebra.exists_sum_mul_eq_of_isSemisimpleRing`: the dual basis lemma for `B` as a right
  module over a semisimple subalgebra `A`.
-/

public section

namespace Subalgebra

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  {A : Subalgebra K B} [IsSemisimpleRing A]

/-- The dual basis lemma for `B` as a right module over a semisimple subalgebra `A`: there are
finitely many `bᵢ : B` and right `A`-linear coordinates `φᵢ : B → A` with `z = ∑ᵢ bᵢ φᵢ(z)` for
every `z : B`. -/
theorem exists_sum_mul_eq_of_isSemisimpleRing :
    ∃ (n : ℕ) (b : Fin n → B) (φ : Fin n → B →ₗ[K] A),
      (∀ i z (a : A), φ i (z * a) = φ i z * a) ∧ ∀ z, ∑ i, b i * φ i z = z := by
  -- `B` is a finite projective right `A`-module, so it has a finite dual basis.
  let _ : Module Aᵐᵒᵖ B := Module.compHom B (RingHom.op (A.val : A →+* B))
  -- This is the definition of the action just introduced.
  have hsmul (a : A) (z : B) : MulOpposite.op a • z = z * a := rfl
  have : IsScalarTower K Aᵐᵒᵖ B := ⟨fun c a z ↦ by
    rw [← MulOpposite.op_unop a, ← MulOpposite.op_smul, hsmul, hsmul]
    simp⟩
  have : Module.Finite Aᵐᵒᵖ B := .of_restrictScalars_finite K Aᵐᵒᵖ B
  have : Module.Projective Aᵐᵒᵖ B := Module.projective_of_isSemisimpleRing Aᵐᵒᵖ B
  obtain ⟨n, b, φ, h⟩ := TauCeti.exists_sum_dual_smul_eq (R := Aᵐᵒᵖ) (M := B)
  have hφ_mul (z : B) (a : A) (i) : (φ i (z * a)).unop = (φ i z).unop * a := by
    rw [← hsmul, map_smul]
    simp
  -- The coordinates `φᵢ` are right `A`-linear maps `B → A`, so they are `K`-linear.
  refine ⟨n, b, fun i ↦
    { toFun z := (φ i z).unop
      map_add' z w := by simp
      map_smul' c z := by
        simpa [Algebra.smul_def, Algebra.commutes] using hφ_mul z (algebraMap K A c) i },
    fun i z a ↦ hφ_mul z a i, fun z ↦ ?_⟩
  conv_rhs => rw [← h z]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← hsmul, MulOpposite.op_unop]

end Subalgebra
