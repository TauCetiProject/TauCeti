/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# The dual basis lemma over a semisimple subalgebra

Let `A` be a subalgebra of a finite-dimensional algebra `B` over a field `K`. Through right
multiplication, `B` is a right `A`-module. When `A` is a semisimple ring this module is projective,
and it is finitely generated (a `K`-basis of `B` generates it), so it has a finite dual basis:
finitely many `bᵢ : B` and right `A`-linear coordinates `φᵢ : B → A` with `z = ∑ᵢ bᵢ φᵢ(z)` for
every `z : B`.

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
  classical
  -- `B` is a right `A`-module, hence projective; split a free presentation by a `K`-basis.
  let _ : Module Aᵐᵒᵖ B := Module.compHom B (RingHom.op (A.val : A →+* B))
  -- This is the definition of the action just introduced.
  have hsmul (a : A) (z : B) : MulOpposite.op a • z = z * a := rfl
  have : Module.Projective Aᵐᵒᵖ B := Module.projective_of_isSemisimpleRing Aᵐᵒᵖ B
  let b := Module.finBasis K B
  let π := Fintype.linearCombination Aᵐᵒᵖ b
  have hπ : LinearMap.range π = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ⟨fun i ↦ .op (algebraMap K A (b.repr z i)), ?_⟩
    simp only [π, Fintype.linearCombination_apply, hsmul, coe_algebraMap, ← Algebra.commutes,
      ← Algebra.smul_def]
    exact b.sum_repr z
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective hπ
  have hg_mul (z : B) (a : A) (i) : (g (z * a) i).unop = (g z i).unop * a := by
    rw [← hsmul, map_smul]
    simp
  -- The coordinates of `g` are right `A`-linear maps `B → A`, so they are `K`-linear.
  refine ⟨_, b, fun i ↦
    { toFun z := (g z i).unop
      map_add' z w := by simp
      map_smul' c z := by
        simpa [Algebra.smul_def, Algebra.commutes] using hg_mul z (algebraMap K A c) i },
    fun i z a ↦ hg_mul z a i, fun z ↦ ?_⟩
  have hz := LinearMap.congr_fun hg z
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hz
  conv_rhs => rw [← hz]
  simp only [π, Fintype.linearCombination_apply, LinearMap.coe_mk, AddHom.coe_mk, ← hsmul,
    MulOpposite.op_unop]

end Subalgebra
