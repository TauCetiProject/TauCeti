/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Adjoin.Basic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.TraceInvariants

/-!
# The first fundamental theorem for matrix invariants

The general linear group acts on tuples of `n × n` matrices by simultaneous conjugation. This file
proves that in characteristic zero each invariant polynomial in the matrix entries is a polynomial
in the traces of products of the matrices. The invariants of tuples are the functions on which
excursion operators are evaluated, so this theorem compares them with traces.

The statement is about any commutative algebra with matrices `Y h` and maps that conjugate them. It
contains the polynomial functions on tuples, and also functions on a representation variety.

The products of the matrices `Y h` are a multiplicative family, indexed by the free monoid. So the
theorems follow from `TauCeti.mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq`, applied to the
subalgebra that the traces of the products generate.

## Main results

* `Matrix.mem_adjoin_trace_of_map_eq`: the statement for invariance under rational matrices.
* `Matrix.mem_adjoin_trace_of_smul_eq`: the statement for an action of `GL n k`.
* `Matrix.mem_adjoin_trace_monoidHom_of_smul_eq`: the invariants of a representation of a monoid
  are polynomials in the values of its character.
* `Matrix.mem_adjoin_trace_freeGroup_of_smul_eq`: the invariants of a tuple of invertible matrices
  and their inverses are polynomials in the traces of words.

## References

* C. Procesi, *The invariant theory of `n × n` matrices*, Advances in Mathematics 19 (1976).
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Remark 11.8.
-/

public section

namespace Matrix

variable {n : ℕ} {H : Type*}

/-- **The first fundamental theorem for matrix invariants.** Let `Y h` be matrices
over a commutative `R`-algebra `A`, where `R` is a commutative `ℚ`-algebra. For each invertible
rational matrix `g` let `φ g` be an endomorphism of `A` that conjugates all `Y h` by `g`. If a
polynomial in the entries of the `Y h` is fixed by all `φ g`, then it is a polynomial over
`R` in the traces of the products of the matrices `Y h`. No compatibility of the maps
`φ g` with products of matrices is assumed. -/
theorem mem_adjoin_trace_of_map_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (Y : H → Matrix (Fin n) (Fin n) A) (φ : GL (Fin n) ℚ → A →ₐ[R] A)
    (hφ : ∀ g h, (Y h).map (φ g) =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A))
    {f : A} (hf : f ∈ Algebra.adjoin R {a | ∃ h i j, a = Y h i j}) (hfix : ∀ g, φ g f = f) :
    f ∈ Algebra.adjoin R {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  -- The products of the `Y h` are a multiplicative family, indexed by the free monoid.
  refine TauCeti.mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq (FreeMonoid.lift Y)
    (map_mul _) φ (fun g w ↦ ?_) _ (fun w ↦ ?_) f (Algebra.adjoin_mono ?_ hf) hfix
  · have h1 : g.val.map (algebraMap ℚ A) * (g⁻¹).val.map (algebraMap ℚ A) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : (g⁻¹).val.map (algebraMap ℚ A) * g.val.map (algebraMap ℚ A) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    induction w using FreeMonoid.inductionOn with
    | one => rw [map_one, map_one, mul_one, h2]
    | of h => rw [FreeMonoid.lift_eval_of, AlgHom.mapMatrix_apply, hφ]
    | mul v w hv hw =>
      rw [map_mul, map_mul, hv, hw]
      simp only [mul_assoc]
      rw [← mul_assoc (g.val.map _) ((g⁻¹).val.map _), h1, one_mul]
  · exact Algebra.subset_adjoin ⟨w.toList, congrArg trace (FreeMonoid.lift_apply Y w)⟩
  · rintro _ ⟨h, i, j, rfl⟩
    exact ⟨(.of h, i, j), by simp⟩

/-- **The first fundamental theorem for matrix invariants** over a commutative `ℚ`-algebra `k`:
the case of an action of `GL n k` by algebra automorphisms that conjugates the matrices `Y h`. -/
theorem mem_adjoin_trace_of_smul_eq {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A]
    [Algebra k A] [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A]
    (Y : H → Matrix (Fin n) (Fin n) A)
    (hY : ∀ (g : GL (Fin n) k) h, (Y h).map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * Y h * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ h i j, a = Y h i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  have : IsScalarTower ℚ k A := .of_algebraMap_eq fun _ ↦ rfl
  let ψ := GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ k)
  refine mem_adjoin_trace_of_map_eq Y (fun g ↦ MulSemiringAction.toAlgHom k A (ψ g))
    (fun g h ↦ ?_) hf fun g ↦ hfix (ψ g)
  have e (g : GL (Fin n) ℚ) : (ψ g).val.map (algebraMap k A) = g.val.map (algebraMap ℚ A) := by
    ext i j
    rw [map_apply, map_apply, GeneralLinearGroup.map_apply, ← IsScalarTower.algebraMap_apply]
  rw [← e, ← e, map_inv]
  exact hY (ψ g) h

/-- **Invariants of a representation are polynomials in its character.** Let `ρ` be a homomorphism
from a monoid to the invertible matrices over a `k`-algebra `A`, and let `GL n k` act on `A` such
that it conjugates all `ρ γ`. Then each invariant polynomial in the entries of the `ρ γ` is a
polynomial in the traces of the `ρ γ`. -/
theorem mem_adjoin_trace_monoidHom_of_smul_eq {k A Γ : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing A] [Algebra k A] [MulSemiringAction (GL (Fin n) k) A]
    [SMulCommClass (GL (Fin n) k) k A] [Monoid Γ] (ρ : Γ →* GL (Fin n) A)
    (hρ : ∀ (g : GL (Fin n) k) γ, (ρ γ).val.map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * (ρ γ).val * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ γ i j, a = (ρ γ).val i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun γ ↦ trace (ρ γ).val) := by
  refine Algebra.adjoin_mono ?_ (mem_adjoin_trace_of_smul_eq (fun γ ↦ (ρ γ).val) hρ hf hfix)
  rintro _ ⟨l, rfl⟩
  refine ⟨l.prod, congrArg trace ?_⟩
  simpa [Function.comp_def] using map_list_prod ((Units.coeHom _).comp ρ) l

/-- **The first fundamental theorem for tuples of invertible matrices** over a commutative
`ℚ`-algebra `k`. If `GL n k` acts on `A` and conjugates the invertible matrices `X i`, then each
invariant polynomial in the entries of the `X i` and of their inverses is a polynomial in the traces
of the words in the `X i` and their inverses. -/
theorem mem_adjoin_trace_freeGroup_of_smul_eq {k A I : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing A] [Algebra k A] [MulSemiringAction (GL (Fin n) k) A]
    [SMulCommClass (GL (Fin n) k) k A] (X : I → GL (Fin n) A)
    (hX : ∀ (g : GL (Fin n) k) i, (X i).val.map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * (X i).val * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k
      ({a | ∃ l i j, a = (X l).val i j} ∪ {a | ∃ l i j, a = (X l)⁻¹.val i j}))
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun w : FreeGroup I ↦ trace (FreeGroup.lift X w).val) := by
  refine mem_adjoin_trace_monoidHom_of_smul_eq (FreeGroup.lift X) (fun g w ↦ ?_)
    (Algebra.adjoin_mono ?_ hf) hfix
  · let c := GeneralLinearGroup.map (n := Fin n) (algebraMap k A) g
    have e : ⇑(MulSemiringAction.toRingHom (GL (Fin n) k) A g) = (g • ·) :=
      funext fun x ↦ MulSemiringAction.toRingHom_apply (GL (Fin n) k) A g x
    have h : (GeneralLinearGroup.map (MulSemiringAction.toRingHom (GL (Fin n) k) A g)).comp
        (FreeGroup.lift X) = (MulAut.conj c⁻¹).toMonoidHom.comp (FreeGroup.lift X) := by
      refine FreeGroup.ext_hom _ _ fun i ↦ Units.ext ?_
      simpa [c, e, ← map_inv] using hX g i
    simpa [c, e, ← map_inv] using congrArg Units.val (DFunLike.congr_fun h w)
  · rintro _ (⟨l, i, j, rfl⟩ | ⟨l, i, j, rfl⟩)
    · exact ⟨FreeGroup.of l, i, j, by simp⟩
    · exact ⟨(FreeGroup.of l)⁻¹, i, j, by rw [map_inv, FreeGroup.lift_apply_of]⟩

end Matrix
