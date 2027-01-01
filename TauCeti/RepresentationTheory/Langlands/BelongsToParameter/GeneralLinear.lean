/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Trace
public import TauCeti.RepresentationTheory.Langlands.BelongsToParameter.Basic

/-!
# Hecke modules that belong to a parameter of the general linear group

Let the invariant word algebra of a group `Γ` and `GL_d` over a commutative ring `K` act on a module
`V` over a `K`-algebra `H` by `H`-linear endomorphisms. This file specializes the relation
`TauCeti.InvariantWordAlgebra.BelongsTo` to homomorphisms `σ : Γ →* GL_d(K)`.

Suppose that `K` is a domain and `V` is torsion-free over `K`. If an element of `H` acts on `V` as
the excursion operator of the trace at `γ`, then it can act on a module that belongs to `σ` only by
the scalar `tr (σ γ)`. For a Hecke operator at an unramified place and a Frobenius element `γ`, this
is the relation between Hecke eigenvalues and traces of Frobenius elements.

If `K` is a field and `M` has multiplicity at most one in `V`, then the semisimple parameter to
which `M` belongs is unique up to conjugation. Without semisimplicity this fails, because the
evaluation at `σ` depends only on the semisimplification of `σ`.

## Main results

* `TauCeti.GeneralLinear.belongsTo_ofMonoidHom_toPoints_iff`: the relation in terms of the
  evaluation at `σ`.
* `TauCeti.GeneralLinear.maxGenCharSubmodule_evalInvariantWord_le_maxGenEigenspace_trace`:
  generalized Hecke eigenvalues are traces.
* `TauCeti.GeneralLinear.trace_eq_of_occursAt`: Hecke eigenvalues are traces, if `K` is a domain and
  `V` is torsion-free over `K`.
* `TauCeti.GeneralLinear.exists_conj_eq_of_occursAt`: over a field, uniqueness of the semisimple
  parameter for multiplicity at most one.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra
open scoped MatrixGroups

universe u v w

namespace TauCeti.GeneralLinear

variable {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {q : Γ →* Q} {d : ℕ}
  {H V M : Type*} [Ring H] [AddCommGroup V] [Module H V] [AddCommGroup M] [Module H M]

section CommRing

variable {K : Type u} [CommRing K] [Algebra K H] [Module K V] [IsScalarTower K H V]
  {ρ : InvariantWordAlgebra (pointsFunctor (R := K) (H := coordinateHopfAlgebra K d) :
    CommAlgCat.{u} K ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) q →ₐ[K] Module.End H V}
  {σ : Γ →* GL (Fin d) K}

/-- `M` belongs to the parameter `σ` if and only if it occurs in the block for the evaluation at
`σ`. -/
theorem belongsTo_ofMonoidHom_toPoints_iff :
    BelongsTo ρ (CrossedCocycle.ofMonoidHom (toPoints K σ) fun _ _ ↦ by
        rw [MonoidHom.one_comp, one_apply, MulAut.one_apply]) M ↔
      ρ.OccursAt (evalInvariantWord K q σ) M := by
  rw [belongsTo_iff_occursAt, evalCocycle_ofMonoidHom, evalInvariantWord_eq_evalOfMonoidHom]

variable (ρ σ) in
/-- **Generalized Hecke eigenvalues are traces.** If the element `z` of `H` acts on `V` as the
excursion operator of the trace at `γ`, then the block of `V` for `σ` lies in the generalized
eigenspace of `z` for the eigenvalue `tr (σ γ)`. -/
theorem maxGenCharSubmodule_evalInvariantWord_le_maxGenEigenspace_trace {γ : Γ} {z : H}
    (hz : ∀ v : V, z • v = ρ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) v) :
    (ρ.maxGenCharSubmodule (evalInvariantWord K q σ)).restrictScalars K ≤
      (Algebra.lsmul K K V z).maxGenEigenspace (σ γ).val.trace := by
  rw [← evalInvariantWord_ι_traceInvariant (k := K) q σ γ]
  exact ρ.maxGenCharSubmodule_le_maxGenEigenspace hz _

/-- **Hecke eigenvalues are traces.** Let `M` belong to `σ`. If the element `z` of `H` acts on `V`
as the excursion operator of the trace at `γ`, and on `M` as the scalar `μ`, then `μ = tr (σ γ)`. -/
theorem trace_eq_of_occursAt [IsDomain K] [Module.IsTorsionFree K V]
    (h : ρ.OccursAt (evalInvariantWord K q σ) M) {γ : Γ} {z : H} {μ : K}
    (hV : ∀ v : V, z • v = ρ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) v)
    (hM : ∀ m : M, z • m = algebraMap K H μ • m) : (σ γ).val.trace = μ :=
  (evalInvariantWord_ι_traceInvariant (k := K) q σ γ).symm.trans (h.apply_eq hV hM)

end CommRing

section Field

variable {K : Type u} [Field K] [Algebra K H] [Module K V] [IsScalarTower K H V]
  {ρ : InvariantWordAlgebra (pointsFunctor (R := K) (H := coordinateHopfAlgebra K d) :
    CommAlgCat.{u} K ⥤ _) (fun _ ↦ (1 : Q →* _)) (map_one_apply _) q →ₐ[K] Module.End H V}
  {σ τ : Γ →* GL (Fin d) K}

/-- If `M` has multiplicity at most one in `V`, then two semisimple parameters to which `M` belongs
are conjugate. -/
theorem exists_conj_eq_of_occursAt (hM : Module.rank K (M →ₗ[H] V) ≤ 1)
    (hσ : (Representation.ofGL σ).IsSemisimpleRepresentation)
    (hτ : (Representation.ofGL τ).IsSemisimpleRepresentation)
    (h : ρ.OccursAt (evalInvariantWord K q σ) M) (h' : ρ.OccursAt (evalInvariantWord K q τ) M) :
    ∃ p : GL (Fin d) K, ∀ γ, τ γ = p * σ γ * p⁻¹ :=
  (evalInvariantWord_eq_iff_exists_conj_eq hσ hτ).mp <|
    h.eq_of_rank_le_one hM h'

end Field

end TauCeti.GeneralLinear
